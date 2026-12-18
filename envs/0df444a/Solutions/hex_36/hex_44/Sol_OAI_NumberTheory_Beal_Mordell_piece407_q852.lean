-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece407_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:31.310013+00:00
-- url     : https://prove2.me/submissions/4413ffd0-4408-4b6d-8670-83e1a10db423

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
private theorem piece407_q852_oai : Chunk 15335404360 15340303624 :=
  certify 0xe9d5e62d10be61e656c7016cfd3aec66047795f6380feee73de5878c5182f4903814fa84bd0ffd5a18792051cf7b2c0b0fb4b0e524b028a1182760b2d7f9465e5807ba8134c92bad33bf4f2c0ae7a7ebefae788db82396044ce7e298fb3c47f77c4b02d6a73d64baae2b08c0a5810007100009000e300027919324d83de96204c51c0ecd90ec8bf69a476b349605f9ddda326809cd2f83240b79a1646ca6ba6212319600f959d660e2fd7025dc7035a9995452efee3a73592065e553ba5e7376a80fc70365e43ec1cf37c48d76380d079efb46aca1817ec5001f26216f95922815f8113ed216314a50172fc080ed5187db2ec279e81c646a6c9f191619a41038862ad6fb182d63821818c3c984ad7cb043e50c0db5163e10e598415a6281fa2c047f720159f8bc502c512a5282de7e9ac8e381d5ce6395671d68fe2f1c0952cfcff9c3969e20f648050dfb788b172a433691c0c598715bb4e3ffdf456481f435ca82425c2225ab1c06b29ce00442f3a95cbe480f8dd80c64c221e8a3192c0ce597efd34756e2a8da9607b0f86b7366986b03e52406f441bdaa9ebcb6af18e04dd6233efd86f0d6dc4cb014dbaf7eb0e6265767ce58188ffed53c57070dca424d02001d60007e001e6000aa52490d806406828362d9a043a836ebd221f42c43b240d6d76b6f5b48beea668e03f497785db049a50c98cb02b1b9b1ae518bb32b18a075a0a0c68c51fafdeac7037a2806c79243c2a26b9207a4cc604eeffda25505240f779f71d930f8fb1298e063ed90d124938e3d50c702781f8d7dc9ba594cc8a06c0bca80deb561b9c24700859c0ef71d50ba2da1819ff52cde54454401045036154196d9ca1ffba618145be4f9cc74dbef3c1031b2a368db5216770a18123ccafdb9e6e25e5c10319609a160e16e47b18a0619e46effc428c2d4e47036efd16c9e5d52e45923818dc94a9c24c3034b151c04e896942f370e1112a28014e4e6592e37fc745c502acbaef04f3e7f7527d9206e38daed9cfbb727c51402201a043b7127c62ca2806743f40d9023050a50c0a6df8e652f831e6a99a4817bd67fb4dd8b803be3c902299871eefe201d2d679206add942da671e7e49b44b02e5faaa171ca7b82284e581b985e5213fb09124f5c903ee8c2b2ffaa8e86f0a25803eb0c59b76607241c102e3117977947a061f50d9a014cd2541c835b3ec7e4700752df3288d978929f8a05caff328349adc809b273408007e800357ffec7ffe680003800018000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15335404360) (instOfNatNat (nat_lit 15335404360))) (@OfNat.ofNat Nat (nat_lit 15340303624) (instOfNatNat (nat_lit 15340303624))) (@OfNat.ofNat Nat (nat_lit 6389681625565049546352402165585768999698250705072993190846515634285850780554563534194756068369015189483737335285887340776501806536156470370446997720627164226872318204017100891153621066075461858474355807616817334621045866235445745263191011905614461450896637143402859101327318906673496628705991045198826649267188609201356972577071017617515069793306575881261034755394419811516299915535926393905858713247026294729626460362790284555436157610295217792987231934889078108648315657587418440339005595185706691436083211724729835032239453138512762938072625557042381183199338331341711023082335890789555260765534266661036152650170533231925532565735725607874930827867143751201873416922212114277171506400116742732845326477567457016660349444213180587798104965036625815946885752359392982752622122661348103802924153030206954218407908829312455179013677137419006106172999469705023404962983409513299374584758366130264666919695619475432682403040213126031535077140249517509480945240761337764792306914138654533053405175615290483789422349293853525844423904567412570019041809678084302620588204229544451715670725361074875452906985049948616156862178279771812345894814230857528587230230492553201754299735127085643455828595345540588248017687414860627027069152207294799900102427953130301653737128507071114144894402118632254058543051055212675363094088636915872980148353986834115702195706750147008594554125834017202446373809800126895675422062369852786151874385038647334595875922408079711730932755886545132824161505696728581552201230675185783347562520723662542030579768315177040090870912401344983087734350973566943024895172009300705958864269738031603044168306457871345681117842601151514837348313325451410323486533827401972520485158034459790766578836740461199819262083884023447139027700765801814671761658615276620050222917501808789837029349590109300786851825279005638596962654445184224215648554352724006497215330523438560109981828379897855773538166170024999192011495712657764897712180131069258322695197886018260654018242988482547946894113434172192869479926731400729060240869270546137013452204373910482455737673739276764623729891310382916606874561353020624481098482673667282357658802613093260036980994422617931779) (instOfNatNat (nat_lit 6389681625565049546352402165585768999698250705072993190846515634285850780554563534194756068369015189483737335285887340776501806536156470370446997720627164226872318204017100891153621066075461858474355807616817334621045866235445745263191011905614461450896637143402859101327318906673496628705991045198826649267188609201356972577071017617515069793306575881261034755394419811516299915535926393905858713247026294729626460362790284555436157610295217792987231934889078108648315657587418440339005595185706691436083211724729835032239453138512762938072625557042381183199338331341711023082335890789555260765534266661036152650170533231925532565735725607874930827867143751201873416922212114277171506400116742732845326477567457016660349444213180587798104965036625815946885752359392982752622122661348103802924153030206954218407908829312455179013677137419006106172999469705023404962983409513299374584758366130264666919695619475432682403040213126031535077140249517509480945240761337764792306914138654533053405175615290483789422349293853525844423904567412570019041809678084302620588204229544451715670725361074875452906985049948616156862178279771812345894814230857528587230230492553201754299735127085643455828595345540588248017687414860627027069152207294799900102427953130301653737128507071114144894402118632254058543051055212675363094088636915872980148353986834115702195706750147008594554125834017202446373809800126895675422062369852786151874385038647334595875922408079711730932755886545132824161505696728581552201230675185783347562520723662542030579768315177040090870912401344983087734350973566943024895172009300705958864269738031603044168306457871345681117842601151514837348313325451410323486533827401972520485158034459790766578836740461199819262083884023447139027700765801814671761658615276620050222917501808789837029349590109300786851825279005638596962654445184224215648554352724006497215330523438560109981828379897855773538166170024999192011495712657764897712180131069258322695197886018260654018242988482547946894113434172192869479926731400729060240869270546137013452204373910482455737673739276764623729891310382916606874561353020624481098482673667282357658802613093260036980994422617931779)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece407_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece407_q852_oai
