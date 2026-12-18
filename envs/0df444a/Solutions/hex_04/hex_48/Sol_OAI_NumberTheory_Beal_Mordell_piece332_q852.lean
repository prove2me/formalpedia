-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece332_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:48.269488+00:00
-- url     : https://prove2.me/submissions/f0b776b7-acef-4551-ba0f-a66b7f84945a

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
private theorem piece332_q852_oai : Chunk 11452135268 11454734792 :=
  certify 0xe8615cec36ad0a0c19f24088354ffb26d3e585e814ec01faf793fce25591c0c62894f61f52ed376059565497e871ce50bf0288ffe3f17a9a2587d8a581e9d0c2c70f0afdcbd030e549082b4ed358df804e622a559327b15b40b2c01283e6ce396a6ea9e80839adbc57e1ba6dfb834d039970a6dd38bdb7e5f8100036fffe4600d14e4cfc22605f0c097660d99d34f7990cf8a68181b253231d97790d35c9036b283a1878259d2c49920469a7222de2de574c1324097d1f14556688fe83ef9606761b2df74ade8d1df14033c774491cfbe7393b8e056393f840f57c8cfe31240cd6984cf90ad8c67178e06d562bbc5b58c6cdef140b39ce07acc0ce43ddee481957dd0ff0bac1d8afc0388bdd40c70f8173462817ca9584cccd87652f0c0ddd6cddd4ac2357318602901a1a3ac1d1e92f403a8434a6471c426760652941c6bd9c35a83f00b410797f659d0db81de1aa55780b13ddbd02643ecf66b88982628c65811aa3fcc35d5b2cc0d9b289782208bc44cae4818fb4ccad5e26307efc0ce20275d1af3792b696481b2e938bfbe4ec2b902dbc7943fc518546658a0598d30f97a05c71c111403c07afa5e8b3645ac6281557155dd3494b2aec064aeae0c5981b0f292879e07ba33cfffbcdcb2eb55021f387defa7f016d278194de9607014e043bc103dd54f39a8944225d819fb8e743aef2317841036e604f9c473dd4e567666cb341526fc03285d1d84c88ce9e0714ae6b5eaa762ae3ffd0650fb36135e06cb88555e47efa2e40b8a0c63fd24d0225e81ca91ef48ad125b503d83b2d3e899c0a709592052940627c5c53264bf018f7811e2fc8756850d920496cf69fcd18ddcaf40a358f49b5953898f4b8e03b1a4adbc92057fb9ddcb033c69db858e0714e3e18165798bfb1d0e9ab900a5447d95036d3ab7a03fccd35ba32be09af4019fba15e8a8e67d63324816611fabf6abcbe0ec0a4fd9d3b9dc3316e068278150d00af1a5f04040601411ea5df08c06debf0097bbe601c2729a378201641d83a97efab300abcbc6e0598c6637820610c76fa0dec459bb0200205fffc794e30c7deff8eeaed8a07161680bb3e4c22c8e54b02964dc4a0d97b3cb6f79204cbc6d1b51481e81c37cb0130c4305c9ddd6b05618074db2ce876329dc044502d27702cec8c2a26328a06f59f83afc9c53c3fd140d6be76edb19c25227e06edee38be88c6590d040e3517a21fd0dfa7bbba66816505b5efb3b594a9c10318a256e2ec72063d1a380a7b478e6d1b1022e7f0b3c0f11e82227b2a696dee28b109a126649bc9c303191c2e12612b4678b5957f6df6bbd8b732f90eae3873f3ad576aab185b7271a13d3656b81afb5390e5a38dedbf1e7b3076be7d1a42a88e04a2ef211f7c1ea6ef400dc200e3e4a6ac1c8179604713984ae9849614b0406209c8939cfd758b7e060199d3f6c0601a3cc302531883ac195130b7a05c7a18c19a32b4038f4ccf96bfb0511a86048191c08b2a2e892e4300cf93177de62a95b8100106fffe0e2cf7613efcebba86c5017e7670c337fd83ffd792041d715fdf702f354eee4b03176e2a55fe456ac55592069583850955dab5d5572401995a94eb4d2af5f9f8e0559a8fee5c6f5e304ac701cc02cac152c0c1698992075b3d1d26a133ed40800868006b7fff47ffef80002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11452135268) (instOfNatNat (nat_lit 11452135268))) (@OfNat.ofNat Nat (nat_lit 11454734792) (instOfNatNat (nat_lit 11454734792))) (@OfNat.ofNat Nat (nat_lit 7013224835182795044948058355487149239048249158621752397387417292695366711107194502707437212911129674185563393523779793173354093382705934307638659195082742469735728107631390573655632766687423206287494461592779217477578825713685835776414915966269854214335749954610392972534192556140290884213699148474220183979415725594776648080869697541132167682691690999142184490320790821085350858664270715139365234155141079719176676406735148890218451173761717805737323578436312692884319236204740193674448730884594126425814004122982587674061857572523568613244665086120217973904209763909232469132083947083375772278499531306029652241560293455637650898697318962020870081325676511936520327309857508771493230230930954537212885487805247316609666211710375941149894225092684216565000981539583381106391215788262466516089762720552350931258940763277138243256438933731021677955117946169809462781559927901793816242086927807684090510419785853442761343612605662462208252374854524647116996930265188814941087636083704208287043129694999930621557410372761087853590316135324347509776771037543756903068527174410133350601089999041447506334747472270334282388526742589771898181847219754070058265857718570955794267722176029968754491616405874326891421960283268189393232615651166814051633391826131966124288412878521574671973072085172227030446757117498312687619002824051708498589785673403425267798676234371678529314246046880400557202126710409820573745916580307919209380396711235669182846749106966317683008810103018002367536244509000011596856933744732804688499410567910544221436510736580718746016192186208125220847197317188532069917658856913661512482529434597401240964411226843076006758114974798532006560869731648351484993196353138625375379449909927122866066553437729650389223614804572234650978285841907384264042413492117341470568484444109563425529750438081417578531774294708283875893905326758335720446102980348594646827744299637590270694301865059807971993552139300527505520845292586315624855183254148605622530244068562992358175271325312979758053564159048430586439681977523978544293390662086560605542587514111454085937271691511454446186515601227082312026597358618887810296809659860325405415964860156640421804174276366058602193148594784813440467697273071533587080421976698734124119607447157231025326071893943358575605598062991810795312995936666188491466361316586471363421098094964956649589499559500360073587238388120227197955092491864172365184120271783657067288134554581263197481269070343622995295803718453388984188280302688089871059477629788623577307933334893323268935335706887464384943446314796491360530065691439549926724806492158033913104403994580334860699065526244566325663973459878009446229403022692162519373654442880601193064701536726524942330850051399305616312847663734644367640517841386289301614846670988841729927020616007867051624312123913999025228473400796050900759157534923479681729904938494965695445861446675061268602969128962) (instOfNatNat (nat_lit 7013224835182795044948058355487149239048249158621752397387417292695366711107194502707437212911129674185563393523779793173354093382705934307638659195082742469735728107631390573655632766687423206287494461592779217477578825713685835776414915966269854214335749954610392972534192556140290884213699148474220183979415725594776648080869697541132167682691690999142184490320790821085350858664270715139365234155141079719176676406735148890218451173761717805737323578436312692884319236204740193674448730884594126425814004122982587674061857572523568613244665086120217973904209763909232469132083947083375772278499531306029652241560293455637650898697318962020870081325676511936520327309857508771493230230930954537212885487805247316609666211710375941149894225092684216565000981539583381106391215788262466516089762720552350931258940763277138243256438933731021677955117946169809462781559927901793816242086927807684090510419785853442761343612605662462208252374854524647116996930265188814941087636083704208287043129694999930621557410372761087853590316135324347509776771037543756903068527174410133350601089999041447506334747472270334282388526742589771898181847219754070058265857718570955794267722176029968754491616405874326891421960283268189393232615651166814051633391826131966124288412878521574671973072085172227030446757117498312687619002824051708498589785673403425267798676234371678529314246046880400557202126710409820573745916580307919209380396711235669182846749106966317683008810103018002367536244509000011596856933744732804688499410567910544221436510736580718746016192186208125220847197317188532069917658856913661512482529434597401240964411226843076006758114974798532006560869731648351484993196353138625375379449909927122866066553437729650389223614804572234650978285841907384264042413492117341470568484444109563425529750438081417578531774294708283875893905326758335720446102980348594646827744299637590270694301865059807971993552139300527505520845292586315624855183254148605622530244068562992358175271325312979758053564159048430586439681977523978544293390662086560605542587514111454085937271691511454446186515601227082312026597358618887810296809659860325405415964860156640421804174276366058602193148594784813440467697273071533587080421976698734124119607447157231025326071893943358575605598062991810795312995936666188491466361316586471363421098094964956649589499559500360073587238388120227197955092491864172365184120271783657067288134554581263197481269070343622995295803718453388984188280302688089871059477629788623577307933334893323268935335706887464384943446314796491360530065691439549926724806492158033913104403994580334860699065526244566325663973459878009446229403022692162519373654442880601193064701536726524942330850051399305616312847663734644367640517841386289301614846670988841729927020616007867051624312123913999025228473400796050900759157534923479681729904938494965695445861446675061268602969128962)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece332_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece332_q852_oai
