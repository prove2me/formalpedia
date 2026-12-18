-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece452_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:41:08.633378+00:00
-- url     : https://prove2.me/submissions/f1a38718-55b1-4b74-b98f-0a7ceb6a6c83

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
private theorem piece452_q852_oai : Chunk 18967958173 18972585492 :=
  certify 0x71572ccf8f4c5498fdde580844b94981dd700dfa9f2c0e61a78d5d1b56acd25e48177414752dbd69d1c1ac902c810e6faf65e883dbf920697efa64d5db0ab687c7034310b6b6e3a2d075d8a016bd98aa389dbc8b3f140606020fe497cb3404822f40097982db753c55a9986067323d0ca70c3c592c30296763b8f90cc31b56180901191bdd37a2eeec04bb5e9177bba4e8de8046fad0c93b96376ec0c3be97e4c947366064c5fd896e1037a0f40a13a49336228efa5e811069bbc71c380db1e31c038c4f9c601668b79e8047491b36cdd5edacbc5037e27ccf0ad3819fe5570aa6635cecfc0fa1921599f40d95877de6807026ccd0e8f5db5014f5bd0e0cc8db0e280b9a0066ae53de318701da1145354023d7b003a9f5476dda9e5ffb104f2ded43fc7014181b82559a1650acdd24a1dfcbaf8768fb6d59a077ad00f9c85ddbc9bf009aeb6cbf81504589e8d869804b96dd15139eb0d88507a79e2e9cd38de1807e0f486c1f1330a732ef09d90327b096d95c47f1b7b85f2fcccdddc1e9fb0c02089b708d10bd95c801c1b6a74aae959d9384b675c067c6903c888e15a724389b531fe7bba80e7f73c0df046c9554599a43b799256d9d44a75cb036fcc38151ef2500e618060141dde5a3ca30bd6793ff5d016ffc1fac3be057dd7e38067249f9065f0ee570875c0c32c4b435601665c1e66db555e44826a2204b01ba03fe91a45171eb8bc599271bcb5bf0005d9f3e7d65790870b63a2012fcf517f30072d3d2edd632e1f1c12b39eb79e028f5b3d2a69faed6001320000a75e714e36f090255de38131161584d84d973830c040f21f871c999567607ca349582495a73a4d7240eab489d7e4ad8b4be8601b56c675e7aa1d7ac138ed300fd022f501d1ed96d0009f000028c02c058f63473fe7eccd000de1bf235ae6b601d63808c38df107eec0af838d2c03da24d994de59456b16480c5e31b6b5b293f541cc901e133fe17056510a08204458db62efdd0c53f0404ea1aa9fe196c8a2a86066f0fe72d4c38c1e7040e7d88523a138b2c8e0801a96d378aa49c5e2fc033180829d55b02792ba9601164cabc7e1baf96611cb031e16b647b680eef878a017ca947bda6147b701a444d863d6694db803b3c8c5cd68a2b500eb72731ed41c34988365813884be03393ff302fc01c5c613d35791b9bc62a17ae0642845cac1831cb6ece96313ba1d7d0af98206522531617dfe42e403a49173162903f8fd86006fbb633c5ae2de99a6633f640f0a50b7994f71b9c7c9a5599691d99c9cf14d2c0136242d4a4454251186023022cdb1aa930d40506063f55652d8b16c3850606b75b6e4182a2d2e908c851a480fe9ea866817693b75c2920b6eec0322776afb9a112f977bfe881e52ef6d53dc02cb83b0ff9bfcea507bfb8606c2962727a2a20013e00006028fb6cb2cd128b626e9a0668d2c4b60fd2696a53cb0074a1fab968470bd92b9205f82e8fa9490fcd96fc70354b8623799e6d025820746b5d21503f13ae6d1409148eadc71910571b860630cc51d1d7abf9ef4044661519defc6afc7e06bf50019ea0952231a24b0152761ff630decf97a01ac8f927016afeae408004e80013800058000080002800008000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 18967958173) (instOfNatNat (nat_lit 18967958173))) (@OfNat.ofNat Nat (nat_lit 18972585492) (instOfNatNat (nat_lit 18972585492))) (@OfNat.ofNat Nat (nat_lit 26867355510356958079521450468128416814355914179319579171700261097958460630155913219221557343709275997829425298072139820315204818555236228672158570642611373831723873613466859419632640511770191997784474615938536039262246700930387507766433098290640415309911439824355907863102913874685423844145853105502600408221891164873434038924327218930165254469630277384785668564434581572814287764887186715820521939583917762478089972269718224309468922310577304735283534877897701494537630954671260537393344116486737453977289380631468368908857490683788128250676571072414787800062439609950132723453970784357850767318297538517694194190647973484025090384122655289879262300341385409132551669103448876267712634938953977819768939064778672336610399226503721267322534804422186874124940438533102223874043964089628463110657410211141785045232017291061128793800275148674897441599817086281629425004500005079362658927179035157846354525515134143626840042955781115599472187997014984062852981436873433045703723204931092721234780919139383928616700706761425288719748441855253477323778402561179733753960013524056442203164754351834743635735033102133180111323786587440683477245464210911748684297411357413583007660809904372076213843089884260296093889349691658822826956472333174913645417033431262069570851655436474578439548498934564614349571828272971914949110684162987964294564244569776929818225818623622863846824762333374337141604615361018312502863415360585773424780477097737023020834902042973713530626952653744920857661576567418423324735398968206078183680600273110500292181788109331808088196764356463463346306240189797768553711296885187490516047948638346455008264480192679360551995376826211830989252834949077441722208297777574450745052382547019887268100404604596629258630726690141556230403034305085031498468319987220725327999604672707344572185188620073523648196638262112749476169190860642263619872601098499157550857691762178750467813999129431124522735787464753005736959143667962270066853613313242531493961413777027662981141643799995862731565425333649407209535995963893098186736887889086361665317876412992210034692932405239942495734652158203922889235169299179171669845585075049244456571553038668728346466486415287533562410441005805635400366637466016888561597595005873150720858340344121253894448586385004451277480764283768068299072762059580171486458950994127768622484512373382111495395581587175402658803785267279756776733603353120586213268139118775491207722960172989870896664603270315874328320297388025638991601416874820813721413847585443934608467287788628403482925304361177993380387419705077632420908994723911534935906962465186491042134696022156338529729867635989104609824320866479969720170860108037721999213297328159874335565369354497072573235135256686216192701932983363638563836939541246959653285181280546795215825073621129926328682134634500) (instOfNatNat (nat_lit 26867355510356958079521450468128416814355914179319579171700261097958460630155913219221557343709275997829425298072139820315204818555236228672158570642611373831723873613466859419632640511770191997784474615938536039262246700930387507766433098290640415309911439824355907863102913874685423844145853105502600408221891164873434038924327218930165254469630277384785668564434581572814287764887186715820521939583917762478089972269718224309468922310577304735283534877897701494537630954671260537393344116486737453977289380631468368908857490683788128250676571072414787800062439609950132723453970784357850767318297538517694194190647973484025090384122655289879262300341385409132551669103448876267712634938953977819768939064778672336610399226503721267322534804422186874124940438533102223874043964089628463110657410211141785045232017291061128793800275148674897441599817086281629425004500005079362658927179035157846354525515134143626840042955781115599472187997014984062852981436873433045703723204931092721234780919139383928616700706761425288719748441855253477323778402561179733753960013524056442203164754351834743635735033102133180111323786587440683477245464210911748684297411357413583007660809904372076213843089884260296093889349691658822826956472333174913645417033431262069570851655436474578439548498934564614349571828272971914949110684162987964294564244569776929818225818623622863846824762333374337141604615361018312502863415360585773424780477097737023020834902042973713530626952653744920857661576567418423324735398968206078183680600273110500292181788109331808088196764356463463346306240189797768553711296885187490516047948638346455008264480192679360551995376826211830989252834949077441722208297777574450745052382547019887268100404604596629258630726690141556230403034305085031498468319987220725327999604672707344572185188620073523648196638262112749476169190860642263619872601098499157550857691762178750467813999129431124522735787464753005736959143667962270066853613313242531493961413777027662981141643799995862731565425333649407209535995963893098186736887889086361665317876412992210034692932405239942495734652158203922889235169299179171669845585075049244456571553038668728346466486415287533562410441005805635400366637466016888561597595005873150720858340344121253894448586385004451277480764283768068299072762059580171486458950994127768622484512373382111495395581587175402658803785267279756776733603353120586213268139118775491207722960172989870896664603270315874328320297388025638991601416874820813721413847585443934608467287788628403482925304361177993380387419705077632420908994723911534935906962465186491042134696022156338529729867635989104609824320866479969720170860108037721999213297328159874335565369354497072573235135256686216192701932983363638563836939541246959653285181280546795215825073621129926328682134634500)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece452_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece452_q852_oai
