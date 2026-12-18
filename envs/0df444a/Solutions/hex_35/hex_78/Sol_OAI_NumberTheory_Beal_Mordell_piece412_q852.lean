-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece412_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:37.07548+00:00
-- url     : https://prove2.me/submissions/3daf5b46-4e89-4084-9c89-328fa9ff3e14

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
private theorem piece412_q852_oai : Chunk 15354789320 15357229288 :=
  certify 0x1e807fccbdadeaa43708e02ea5d7f211c162cc1c302ac1aaea2657467619e381a9d82e46442f3a287b1c072af53f639c3248876280d819092190c2cefc371c0d6dcf8751d861070be280b9f40b7e7a2f2cbb5c50388e36b2097a1c4d0e180f76b62af65becc6cfc03b065e13b0059cd17e071965490d01d69aa2c3010a04171db82462d9a181544ea6657f556f8efc00f3032df3dbe8266608103ab440046080e0830c0a55b84e522df140de802cd037f1afea88e6fc09158504b88bddc4f7e017aa1982a1564826731407e861d0ed96c493d6080dfd79ecf85cf209cfc0edd9af17d36a61d6ea6481fa6bb72106155b5026468141c0be1a397a061f99cb30efd5d9e970cb02d296ac6cd9985407a0437fada44baa51b2db72403c667887df03f6606c6dbc0bd678c22ef4002b2294f7b5eff29728e0535a1083a8e0b146f40236077f18e1f1c17606c3bbbec4d197b1a8b470338f4a529d79fef7201fa96cd2332787ecdea8663640d8cfb3c4b9ae8c975ff5c878cbb1ddc8976914041b895b80b5d8194190220ae066059d8f6540d536f88196d81d5b130c0f78c9a0726ec4347b0a3df450403c9a82c6eb7a41c41cbf6a60765957f97e93cfb6f727997fb48bf2cc58c8a02bf2331aa3f145ac93eb3530159bf7c74871a969e40cc76292e186a3e863240e5987d9dc9aaf1f42080b49e3b9c7060582aec8fbd5030d92319e88cb969f6747da89fa63e6d70e34b00e614d403b2788436bd613aa04292e030b3d4bb2ef3c7e7a594e04646787920762b95c522aa2392bf0372060dbb516cc15882380974cf20de1b1ad87f3d65103bf415a43b34cd96da21d04a16d24f27feaacd035f57bd74472714618206b7af384fe5f27b7e6e19477731d474d23aa4f81fb32066f7627b36b922d8f240160288ac18b95da9e74876dc706ca423040e017c3ee01df2529e808ebd577e72364e0f545030c11000378597927d27906bfc4f9a077c232b6cfdacd6a35218c5dc8f1683af70f9e007283e4598a40c39c35396af8a28d6634be481c624fbc07939044bd03572b60cb50b7f8d40b93872c0391e30754a22783da90e05db9b64e10f6d6a62eaa06193ce8872734b2e8c4253120618303ed389206087987aa3433e281a687ed7bbaec6594e424d9b101aa54adf8ac4aeb417b9c2eba34c025f87f104a47d65d169aefadc55e86314ff2402702ca5f6e891875e819ed99fe180c0afbf47a514e88c7a86db081f573d5e95d687aa292ca9df94e5d49014c0d5c1ab2f31c59da72c0aee90ffccfc259be49036d069d60499791aac6bda9c04e959e48fd770c8e254da781ebb4034da6c4fb4e8bba4914b75899168b8a0536d42afd5296ff9bf031fef4b0b11e842c2306581b761748a579dbfa5a505d0104ebd975b0b22f6332dd07799a00bdd54c0f66c49032f7fbbc495d585b77f23d67561bea59058ab2c0feb41a66d3eec1f9580ee8201a0b2c390d39f9f6799d574a926268c197ea93ed5aa03d70b13c38d9bb36ef52ccf361497e28df8309a0658c93b0e06874ca5c300ce40883cb8a1a0dfa339a06064cb9dd401d2adfef512360857a6004f8c90406573ce5eaf2a0ebc7e01e5221ef5502ae7af763412d41b79e626cf06ce14d0ac5b32c0dc55351c3b8bde336081acb89a46f9676aa7c2357545529976e9b316f54fabe7558619ac224a23c8664da0f4d50361527b4e2b56c5b79121a4b5075aa525e351c0d2d92878c45993f2bd6a55ac58ed737f8fc83bcaa58d76b51e0000b8d230932b87b7a6060b86dc36745e0b6f09e0acd65db8bf881d729a066e506a3278ae397343034c54378d8bcdcecad5329a89a524c18ed43f3ed6b7569b0cbde37f757e897a3f991a980e4b8b7331647d4dbdf6f0a70541bc47cdc6196066d7f65fbd972688d8fbfbb5a3705b0571df13e10030f5836b8301aa2ffcc32757f69fa5d26d5d67bb04824b71340eda7230cecee665a208154f14259fd159f9322b2c0e8c3ebc07e39647f7c69aaa1cd9c77034b97c123520e7ec4fc2d728b9cc763c5c4f97ec8186889347b0ab32dbd8003f7fff4800587fff2ea53cbb9263a8f32c3796002bde9be93e401195e72408026ebb366e781f68fe481843258a6a73abbc153c902cde1c596c67b313268a01a6eb7a95c2bf203d040d87f87af8458cfa41e280614b02e53f27a27a70c0800578002c7fffa7fff680003800018000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15354789320) (instOfNatNat (nat_lit 15354789320))) (@OfNat.ofNat Nat (nat_lit 15357229288) (instOfNatNat (nat_lit 15357229288))) (@OfNat.ofNat Nat (nat_lit 334250997367788424775056599602457403413993855830485675437175169542307777217481970953060320430613519326710337888301423315035192184872364184928927841589417460417966059407144880642998104630878160958925563823937489040061654184412500936585331266325057166740853319389594048133553738117616162179570637739883097054024926894496048422882879510043971812196553918416352995485940991670433826301317579662390640172943583683199319106574870158815139553374340659754744284101124012372149615980751802435196246060773818902319773797525770796814016530514292669333259875780585179495230315676347216681781503266810554848820164286184139068105388617950221472863281396865486704481936686156760337616606487863749021957520931190907879188525146974346467790118667782624777309813289655333041863178928181357568475228713961094398285966171793555449600930474919459765143607107590216685234961219028780627285490080677645556818976410095749493733323802482088919776702648014651174650364017342801097749662587488385502016492876566820397100283792662851236971651332001435927110847312780788498451773805989635798951321901590695468106841314425139164358850566589288235915308485163239071062493812347382457496527672938016489931690637199606481470565010845555223316285048271757340270780151952688392378524682104718158249708084291848998036554501165174714045948016476805237614501324648660891306057389181499356423836108197715422975657792602211402310154649123614959814007702053097078493748227252148577335422910272935833047238712880033043510365857031420702372685365482665082606735785596483808759581739727136463960087861884990881697937752942861359318330904209916792682748703417021814929547993322332116429912367314004595830504705094664765137999777311483536917374425402839326099602604882462392858027069033689211794429520711456775035032278655306441830552869989842849676937348003155709928505419291654868441951047558470969858097876626890823070719399950370017304007119464696880949070243227496873192108883358544385264916266305846463594803380779659635032612750697357392439487957100529781144856915014445731130736321180500567861541066545813946046250968221455964046493313694808904757412482632600225032650802633067550870108509960230618153105388612515271227621580326975623393279168242612270254217158497667743972106943958269937945827490407776346515151320478297813970818015206376808132366086906003664476561161879660903590033774542629146719123442811775692445229081478721520146189628329399536658173164447410053142951662235599696864581069564831116049812860793367157578084935053485469205244390723185706304949568779437009514364057967422969788627866367750178045650997817242495743105651075809496294786442276826591555260357230576405695798643798143010627104998004280614216298843601052256806511226178670829227279365165007694906322002835281641404028835905787569306542385326357248549731274056403624980150221472873774550406789643246400344661603387324694947821153396861597747846713692324169171225665267042461041369952820294980346819384647967978140337086040943152173413662144131185022905877114385607688085669496841163039227368992445767838464190212128659589228759711038084615819562732727746173171148128937545159644399514132532595791569904656987708716913485553865003775095620979015447687519676145093292543611242493112582112491014315347451453387848691300328665150651718824833617945889270691421339608021960013087326476789531941357230101593651791681196891866681282644278815758212991027005070870730017390302861751905362527209825216050580340713975416624054500380188521551890960800411158060977800778070697934750564879860518307077625140867112854089817786091385824320588489813440130599160029964312414383559142448594088856571729921106064639642604892688054917438228687268834439196630289891561945318577301166477023821347454495297359647140034711110224738093317330901289412585388424981728740900843776514351046013551640579) (instOfNatNat (nat_lit 334250997367788424775056599602457403413993855830485675437175169542307777217481970953060320430613519326710337888301423315035192184872364184928927841589417460417966059407144880642998104630878160958925563823937489040061654184412500936585331266325057166740853319389594048133553738117616162179570637739883097054024926894496048422882879510043971812196553918416352995485940991670433826301317579662390640172943583683199319106574870158815139553374340659754744284101124012372149615980751802435196246060773818902319773797525770796814016530514292669333259875780585179495230315676347216681781503266810554848820164286184139068105388617950221472863281396865486704481936686156760337616606487863749021957520931190907879188525146974346467790118667782624777309813289655333041863178928181357568475228713961094398285966171793555449600930474919459765143607107590216685234961219028780627285490080677645556818976410095749493733323802482088919776702648014651174650364017342801097749662587488385502016492876566820397100283792662851236971651332001435927110847312780788498451773805989635798951321901590695468106841314425139164358850566589288235915308485163239071062493812347382457496527672938016489931690637199606481470565010845555223316285048271757340270780151952688392378524682104718158249708084291848998036554501165174714045948016476805237614501324648660891306057389181499356423836108197715422975657792602211402310154649123614959814007702053097078493748227252148577335422910272935833047238712880033043510365857031420702372685365482665082606735785596483808759581739727136463960087861884990881697937752942861359318330904209916792682748703417021814929547993322332116429912367314004595830504705094664765137999777311483536917374425402839326099602604882462392858027069033689211794429520711456775035032278655306441830552869989842849676937348003155709928505419291654868441951047558470969858097876626890823070719399950370017304007119464696880949070243227496873192108883358544385264916266305846463594803380779659635032612750697357392439487957100529781144856915014445731130736321180500567861541066545813946046250968221455964046493313694808904757412482632600225032650802633067550870108509960230618153105388612515271227621580326975623393279168242612270254217158497667743972106943958269937945827490407776346515151320478297813970818015206376808132366086906003664476561161879660903590033774542629146719123442811775692445229081478721520146189628329399536658173164447410053142951662235599696864581069564831116049812860793367157578084935053485469205244390723185706304949568779437009514364057967422969788627866367750178045650997817242495743105651075809496294786442276826591555260357230576405695798643798143010627104998004280614216298843601052256806511226178670829227279365165007694906322002835281641404028835905787569306542385326357248549731274056403624980150221472873774550406789643246400344661603387324694947821153396861597747846713692324169171225665267042461041369952820294980346819384647967978140337086040943152173413662144131185022905877114385607688085669496841163039227368992445767838464190212128659589228759711038084615819562732727746173171148128937545159644399514132532595791569904656987708716913485553865003775095620979015447687519676145093292543611242493112582112491014315347451453387848691300328665150651718824833617945889270691421339608021960013087326476789531941357230101593651791681196891866681282644278815758212991027005070870730017390302861751905362527209825216050580340713975416624054500380188521551890960800411158060977800778070697934750564879860518307077625140867112854089817786091385824320588489813440130599160029964312414383559142448594088856571729921106064639642604892688054917438228687268834439196630289891561945318577301166477023821347454495297359647140034711110224738093317330901289412585388424981728740900843776514351046013551640579)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece412_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece412_q852_oai
