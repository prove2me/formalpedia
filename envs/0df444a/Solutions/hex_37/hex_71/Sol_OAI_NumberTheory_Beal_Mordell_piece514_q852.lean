-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece514_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:10.620393+00:00
-- url     : https://prove2.me/submissions/b612a015-55c7-401c-9289-9c5a6cf2b82a

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006
import Definitions.hex_6b.hex_8b.Def_OAIQ852BL009
import Theorems.hex_f1.hex_aa.Thm_OAI_NumberTheory_Beal_Mordell_Check_fast_eq_q852
import Theorems.hex_5d.hex_75.Thm_OAI_NumberTheory_Beal_Mordell_Check_sound_q852

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Certificate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certificate

Kernel-checked proof of the finite exclusion. Each large integer literal
below is a tape of witness data for a piece of the search. We rely on Lean
kernel reduction on naturals. Each piece certifies that the optimized
checker returned exactly 1 (success) on its interval and tape: this proof
of equality is just reflexivity.

The Python in the comment is for reproducibility of the data; **not**
used by Lean and **not** needed to trust the proof.

### How the data was found (explanation only)

The checker proofs don't depend on any of this. To find a witness for a
form, exponent, and line information (if applicable), the idea is:

* Look for a projective root of the cubic mod T (respecting the line
  mod 3 when supplied). Use Newton lifting. For a simple starting value,
  use coordinates adapted to the Hessian, which should have rank one
  mod |z|: take a basis v,w with H(v) a unit and w in the kernel.
  One can then expect F(v+xw) to look quite linear mod |z|. If 3 divides
  z, divide out a 3 and use the line for any ambiguity.
* Take the lattice of vectors aligned with the root mod T (mod T/3 if
  divisible by 3). We choose a short vector in the lattice in a suitable
  metric via binary lattice reduction, and take the primitive part.
  This is to trade off good archimedean behavior against large gcd of
  F with T (still giving a good lower bound on the determinant).
* For a radial witness, use the same positive metric as in Reduction.
  For angular witnesses targeting L < H(t) ≤ U, seek vectors near each
  real projective root r. Heuristic: write x = h(r,p), y = det(p,r).
  By the bracket and syzygy,

      H(p) = (x² − z y²) / H(r),
      F(p)² = y² (3 x² + z y²)² / H(r)³.

  Near r, dividing the left side of the angular test inequality by
  2 H(p)² gives approximately

      (T² x² + 9 U L² y²) / H(r).

  Thus a natural metric for the shortest-vector call. Limit the band
  width by trial and error, to have the checks pass.
-/

/-
Python 3.10+. Prints the section between BEGIN/END markers below.

from math import gcd, isqrt

TOP = 93750000000
DIRS = ((1,0), (0,1), (1,1), (1,-1))
BIAS = 2**19

def add(p, n, q):
    return p[0] + n*q[0], p[1] + n*q[1]

def det(p, q):
    return p[0]*q[1] - p[1]*q[0]

def dehom(p):
    x, y = p
    n = gcd(x, y) * (-1 if x < 0 else 1)
    return x//n, y//n

def gauss(p, q, dot):
    # Shorten q by p; repeat until reduced.
    a, b, c = dot(p,p), dot(p,q), dot(q,q)
    for _ in range(1000):
        if a > c:
            a, c, p, q = c, a, q, p
        if 2*abs(b) <= a:
            return p, q
        k = (2*b + a) // (2*a)
        q = add(q, -k, p)
        c += k*(k*a - 2*b)
        b -= k*a
    raise ValueError("reduction")

def lattice(Z, F, dot, T, line):
    # Find F(v + Xw) = 0 mod T. Adapt the basis to make this easy.
    v = next((1,y) for y in range(Z) if gcd(Z, dot((1,y), (1,y))) == 1)
    k = dot(v,(0,1))*pow(dot(v,v), -1, Z) % Z
    w = add((0,1), -k, v)
    g = gcd(Z,3)
    # Interpolate F(v + Xw)/g. Then linear start and Newton lift.
    a, d = F(v)//g, F(w)//g
    plus, minus = F(add(v,1,w))//g, F(add(v,-1,w))//g
    b, c = (plus-minus)//2 - d, (plus+minus)//2 - a
    s = Z//g
    x = -a*pow(b, -1, s) % s
    if line and s % 3:
        x = next(t for t in range(x,3*s,s) if det(add(v,t,w), line) % 3 == 0)
        s *= 3
    while s < T//g:
        # All prime factors now present.
        s = gcd(s*s, T//g)
        deriv = b + x*(2*c + x*3*d)
        x = (x - (a+x*(b+x*(c+x*d)))*pow(deriv, -1, s)) % s
    return add(v,x,w), add((0,0),s,w)

def roots(a,b,c,d,z):
    # Integer approximations to real roots used to aim witnesses.
    D = 2**180
    if a == 0:
        yield (1,0)
        if z < 0:
            v = isqrt((9*c*c - 12*b*d)*D*D)
            yield (-3*c*D-v, 6*b*D)
            yield (-3*c*D+v, 6*b*D)
        return
    extrema = []
    if z < 0:
        v = isqrt((b*b - a*c)*D*D)
        extrema = [(-b*D-v)//a, (-b*D+v)//a]
    stop = (2 + 3*b + 3*abs(c) + abs(d))*D
    b,c,d = 3*b*D, 3*c*D**2, d*D**3
    up = True
    for lo,hi in zip([-stop]+extrema, extrema+[stop]):
        while hi-lo > 1:
            x = (lo+hi)//2
            if (d+x*(c+x*(b+x*a)) >= 0) == up:
                hi = x
            else:
                lo = x
        yield (hi,D)
        up = not up

def solve(tape, z, roots, F, dot, m, T, line):
    Z, weight = abs(z), z + abs(z)

    def metric(r,s,t):
        return lambda p,q: s*dot(p,r)*dot(q,r) + t*det(p,r)*det(q,r)

    radial_metric = dot if z < 0 else metric(roots[0], 1, z)
    p,q = gauss(*lattice(Z, F, dot, T, line), radial_metric)

    def stats(v):
        f,h = F(v), dot(v,v)
        k = 1 if line and det(v,line) % 3 == 0 else 3
        n = gcd(T,f)
        return f,h, n//gcd(n, 3*(k*h)**m), h**3 + weight*f*f

    def emit(b, vectors):
        tape.append((7,b))
        for x,y in vectors:
            n = max(x.bit_length()-1, y.bit_length())
            tape.extend([(6,n), (n+1,x), (n+1,y + 2**n)])

    def band(L,U):
        vs = []
        for r in roots:
            t,_ = gauss(p,q, metric(r, T*T, 9*U*L*L))
            v = dehom(t)
            f,h,M,S = stats(v)
            if 2*(L*L*U*f*f + T*T*S) >= (M*L*h)**2:
                return
            vs.append(v)
        if z < 0:
            r,s,t = vs
            if dot(r,s)*dot(s,t)*dot(t,r) > 0:
                return
        return vs

    v = dehom(p)
    f,h,M,S = stats(v)
    b = next(i for i in range(64,-1,-1)
             if S*(2**(3*i) + weight*T*T) < (Z*M*M)**3)
    emit(b, [v])
    while b < 64:
        for i in range(64,b,-1):
            vs = band(2**b, 2**i)
            if vs:
                emit(i, vs)
                b = i
                break
        else:
            raise ValueError("band")

def leaf(a,b,c,d,tape):
    # Mirrors 'form', 'sieve'. If no tape, just for chunk cost.
    if (b*c-a*d) % 2:
        return 2
    A,B,C = b*b-a*c, (b*c-a*d)//2, c*c-b*d
    z = B*B-A*C
    Z = abs(z)
    cost = 4
    if Z<2 or 3*A*A > 4*Z or 27*a**4 > 256*Z or gcd(A,B,C) != 1:
        return cost

    def F(p):
        x,y = p
        return a*x**3 + 3*x*y*(b*x+c*y) + d*y**3

    def dot(p,q):
        (x,y),(u,v) = p,q
        return A*x*u + B*(x*v+y*u) + C*y*v

    aims = None
    for m in range(5,84):
        T = Z**m
        if T*T*Z > 2**167:
            break
        cost += 5
        if Z % 3:
            lines = [None] if any(F(v)%9 in (T%9, -T%9) for v in DIRS) else []
        else:
            lines = [v for v in DIRS if F(v)%9 == 0 and dot(v,v)%3]
        for r in lines:
            cost += 9 if T.bit_length() > 60 else 25
            if tape is not None:
                if aims is None:
                    aims = list(roots(a,b,c,d,z))
                solve(tape, z, aims, F, dot, m, T, r)
    return cost

def digit_info(pref):
    if not pref:
        return 3750000000, 25, lambda a: a
    if len(pref)==1:
        a, = pref
        return 150000000, (a or 14), lambda b: b-(a==0)
    if len(pref)==2:
        a,b = pref
        return 300000, (445 if a else 2*b), lambda c: 222-(b*b-a*c) if a else c
    a,b,c = pref
    bound = 37169 if a else min(37169, 204*b*b)
    A = b*b-a*c

    def digit(d):
        t = b*c-a*d
        if 2*b*A-a*t < 0:
            return -1
        return max(-1, 4*bound + t*t - 4*A*(c*c-b*d))

    return 1, 8*bound+1, digit

def scan(left, right, tape, pref=(), key=0):
    # Mirrors 'search'. Emit tape and yield cost events.
    if len(pref)==4:
        yield key, leaf(*pref,tape)
        return
    w,n,digit = digit_info(pref)

    def lower(k):
        x,y = -BIAS, BIAS-1
        while y-x > 1:
            m = (x+y)//2
            if digit(m) < k:
                x = m
            else:
                y = m
        return y

    yield key, 8
    i = lower(min(n, max(0,(left-key)//w)))-1
    j = lower(min(n, (right-key+w-1)//w))
    if tape is not None:
        tape.extend([(20,i+BIAS), (20,j+BIAS)])
    for x in range(i+1,j):
        yield from scan(left, right, tape, pref+(x,), key+w*digit(x))

def chunks():
    left = cost = 0
    for key,c in scan(0, TOP, None):
        if cost+c > 3000 and key > left:
            yield left,key
            left,cost = key,0
        cost += c
    yield left,TOP

def join(i,j,depth=0):
    if i+1 == j:
        return f"piece{i}"
    m = (i+j)//2
    sep = ("\n" + "  "*(depth+2)) if j-i > 4 else " "
    return "(Chunk.join" + sep + join(i,m,depth+1) + sep + join(m,j,depth+1) + ")"

def generate():
    for i,(left,right) in enumerate(chunks()):
        tape = []
        for _ in scan(left, right, tape):
            pass
        n = 1
        for b,x in reversed(tape):
            n = n*2**b + x
        print(f"private theorem piece{i} : Chunk {left} {right} :=\n"
              f"  certify {hex(n)} (by inline_nat_rfl)\n")
    print("public theorem exclusion : Exclusion :=")
    print("  Chunk.all\n  " + join(0,i+1))

generate()

-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell

private theorem certify {l r : ℕ} (tape : ℕ) (h : Check.fast l r tape = 1) :
    Chunk l r := by
  rw [Check.fast_eq_q852] at h
  exact Check.sound_q852 ⟨tape, h.symm ▸ Nat.one_ne_zero⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem piece514_q852_oai : Chunk 22888997628 22915800000 :=
  certify 0xc000dc000d4000d4000cc000cc000c4000c4000bc000bc000b4000b4000ac000ac000a4000a40009b9e3df994cb5993043c70316b1c220404fb4b6b23810003100025d67333d080f3c9675ef2c0a2b0251db69a319eccd9607f6e4218f063b9ccd0b240a6f64045e6eff1325be4819b9021d4923ba8fddcb2c000bc8b8fb9d7be4f99a48100059000234282ae614c50f71c42f2c0cc7b7dcf5a4264cb26e480644e7701bfe19f8db8b2c0eb3b666a55ecf5c43d6960153d99913ed31e3dff140e488baef641a75afa41960609093b08649ce64f892407680b684cbfa0587518e03ceaa69bca62952e32b240138f709bbd06e33f1939606a9eba328b56ca568fc7036983e6be9b9ad353d8a00e92d7d2c58615f9447240e676276d006c209084e4804efc39d335958b7efc0120ec1f78e1bb99ade64801b37f916fb09ba37a4503199c2ab2d73d1bf8399201f9b51abb559869d4314031f9465103465d17602b4ebb3bd6cfe6c6c8b24080034800103442cba60ccf5f6300396000de5cdca300e441669cb03380e2d40a500f1969e9206a325c56411b8552dc300a123ada7ad6fdd6646381a14e0f3c90348ac4df72c0571c12161d130851ff8e00d1809532e4c83e95b124093476ae52ce4522acd8e071e31b87b1caf80d2cc700ab1750b72f478787ac9201f4a8372771adba1a11400aced8abe49b5387f8604001d400079dde60f65cf15c4fc7c700f3757e11df2c19ccd265804c1ac3f758ecdcec304902147b164b7ddad118bb920651e7a0a1c3e9c4ca1c7009ee247303f9b880227920067bcfeb2a299e7970c703fdff7029b3b5697bd792055b074831ff8c106c3140d2b7ed6b49b08e8ff3a480519588f875e6546d7b1c01691d79e693b109f4fa481900cbec75097eb3efc034716135cec9cd3c2de4806f65afca3423d5446cc90307ac2e5ce801321f2192021303bd5dd38077f15c701f911bd05fe66b520f8a04dc35ae7f8fa687bbb1402fcfdfa4a78f1359362805b21f78a69c85dbabc500edfe4c1262424ae4ea9200335158838f689472c300176502d9155850ab863818cb5f07d20400a97cb1c0f7f04c3911545734748e00e06d8d15afad1a967c700bf091000b6afc444d8a0136a7276e7b533933f000da07b4afe496930f8a0234320cedcdf97f2bf02000fa0003810949c77e5da3c046f92047db07dbf1e0f500f40dd7ae6d487f20a40638e01a83c60169b4b208e6c7038b4f7c86a9d109ef08a02a8de301f6a18f94c9c701f48a49cea7113ac726380043801cdfc50425250c050f1bbe8287cd6fd078e00e1cd55d915bc15df040913d96adefda1485e8607d5a12c97294ceaf6d14020bd5df94b1571d9386040020c0006ab51b18c5f80bdc2440734011e72aef387cd3357e074efae9ea4f6e3fb293240f4b67cd24cfc544934e4805e58448990a158e83bc900e41f280b71db6e1c47920180dc34a0317bfb4853240877dba58fe684078f48e0784cd37a38a35b601db240c112c934c6d5a3f060808dbe58d0f817f83571c90397c67b51cae5b93d02381882477e9905d2f88dfc90120ab1c3469ab373ec63817700d0a0b4b5194d2f1c0c092b348eb9600ff4e28051c51697926054fa531c03b854b4c300d1a8efe280d4d4a1f3bdb8180bd005370e3551c34bb75f8a0714c2ee22939af00752b9ce1daf6bec238a00e2059f41e835bcb0f1406397bf9ae7d160fe78603e67858b9f07e432f402873145c912ae3876080abd66bfbf700a5f330c080043800168001c8000c80003800018000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22888997628) (instOfNatNat (nat_lit 22888997628))) (@OfNat.ofNat Nat (nat_lit 22915800000) (instOfNatNat (nat_lit 22915800000))) (@OfNat.ofNat Nat (nat_lit 108289015076901496576364635511094227552057116030288641853406033783933404026063029280199864833039650982876537124232357696904650099297498827900381003671709567358125461655474159937875610397800657141079658949939105559928350636624239059388088265087740770298605450137972704628337895767546376850687442370534607530695075832179814342420276569390113370725332827683788403717350075606041180619201151562665739189681530200398983257092123566033822733195055721101611130449859910304335765211503088283117553152915976921197356132027500382923277943886003523054691553658401835726594776657763104642890002783502613096051928639000470558328855380792731522503541675034088998224482658478323737883125571654436114154849676346562934563252579265571714120470962801108707173777465775067158563344275598220752267325814545504605650521012188468451773236244323160892606631328285466743615580018443609067325817826050473233691981307004602640013430564214684003131674164832635965824412605696059352953138215747354165980266019999136489453478381647283869399300660768048217598857676942785353502126069711898824560905013583577025539138532324323312795143820478093784381772053728304429726941913065084922169931114112545087096475879385527534273460251906240865407249476874028094520058291119804442124244659907172176877043991033552925546288924814251424620264479063067074854553931395044935565722299074869557748007439812614803137641046234185615369696025391851440929759482563393027857696151484852584911062505859840413747005982772914077118887759516763715218979776233267309702841787281084718938776864905762517615836927405551457947251833516289694378950415341352648652142334846131736309452987721605095511931609475776501310459664383484231422926866799212839409785030979618665279730067906538878057742820295042049047911855083527527833879747614109539436561388313278546686343250815755098186102089720253353339836784542890269550368821467876931215876273859268161455181104344111880408877941664734181532168908637807374637612190166942265864723324967239364256731891185672317232309604697380664140213768196246884510113006659554812552138253419132109194211915802463262020653881677552028729728152013585363546276477596821730662760618034631247834248955601652561356667374364897694751297851415461443083047653899331151521247182719114965135154936737219323128217968472751212023371494449188493128636640360383903190892970888320438491753287206452487925787861319413607911414004173014508924851153229196202172501258376235265830858822651842373139498307334820366207834202778816864782560484823772130345201609905045392385219680138287867188272014480435968504267585908811981126861654916295359548377398147261045841210588767132421388726886429690832601530316046941645393771204370997865041545873308528771679794044482208878795450850702773369569376662831484420390558285676042265255625428317792172394858570195658910782046779447922274894697321608968561215632437426632782900606680624211202968829648813695917241562156965900085590138576220010508512365073602028835642538085250080549273783620009252659701723554669857633317660078173039343598730579701911829802369929949435352731516230891161099529879557) (instOfNatNat (nat_lit 108289015076901496576364635511094227552057116030288641853406033783933404026063029280199864833039650982876537124232357696904650099297498827900381003671709567358125461655474159937875610397800657141079658949939105559928350636624239059388088265087740770298605450137972704628337895767546376850687442370534607530695075832179814342420276569390113370725332827683788403717350075606041180619201151562665739189681530200398983257092123566033822733195055721101611130449859910304335765211503088283117553152915976921197356132027500382923277943886003523054691553658401835726594776657763104642890002783502613096051928639000470558328855380792731522503541675034088998224482658478323737883125571654436114154849676346562934563252579265571714120470962801108707173777465775067158563344275598220752267325814545504605650521012188468451773236244323160892606631328285466743615580018443609067325817826050473233691981307004602640013430564214684003131674164832635965824412605696059352953138215747354165980266019999136489453478381647283869399300660768048217598857676942785353502126069711898824560905013583577025539138532324323312795143820478093784381772053728304429726941913065084922169931114112545087096475879385527534273460251906240865407249476874028094520058291119804442124244659907172176877043991033552925546288924814251424620264479063067074854553931395044935565722299074869557748007439812614803137641046234185615369696025391851440929759482563393027857696151484852584911062505859840413747005982772914077118887759516763715218979776233267309702841787281084718938776864905762517615836927405551457947251833516289694378950415341352648652142334846131736309452987721605095511931609475776501310459664383484231422926866799212839409785030979618665279730067906538878057742820295042049047911855083527527833879747614109539436561388313278546686343250815755098186102089720253353339836784542890269550368821467876931215876273859268161455181104344111880408877941664734181532168908637807374637612190166942265864723324967239364256731891185672317232309604697380664140213768196246884510113006659554812552138253419132109194211915802463262020653881677552028729728152013585363546276477596821730662760618034631247834248955601652561356667374364897694751297851415461443083047653899331151521247182719114965135154936737219323128217968472751212023371494449188493128636640360383903190892970888320438491753287206452487925787861319413607911414004173014508924851153229196202172501258376235265830858822651842373139498307334820366207834202778816864782560484823772130345201609905045392385219680138287867188272014480435968504267585908811981126861654916295359548377398147261045841210588767132421388726886429690832601530316046941645393771204370997865041545873308528771679794044482208878795450850702773369569376662831484420390558285676042265255625428317792172394858570195658910782046779447922274894697321608968561215632437426632782900606680624211202968829648813695917241562156965900085590138576220010508512365073602028835642538085250080549273783620009252659701723554669857633317660078173039343598730579701911829802369929949435352731516230891161099529879557)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece514_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece514_q852_oai
