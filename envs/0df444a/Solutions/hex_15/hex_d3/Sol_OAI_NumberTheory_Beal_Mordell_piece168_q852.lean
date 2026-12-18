-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece168_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:05.656162+00:00
-- url     : https://prove2.me/submissions/324d2ae9-fd7c-4899-8fc6-692d4560a2e6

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
private theorem piece168_q852_oai : Chunk 3817048780 3817051596 :=
  certify 0x4cabf95875feb311982024a76fd6a9cdec1911353357015bea50bb27b4aa71eb1576639b793baa4f403b8a9cb88c3d350648f18aa81ec374729a6bee4dbb253ba5be3cf52e9c03648076ff840d43a42875c10159d4904d5aa2e4570c4f6eb80f80197758bd42cdbc418f33d751d1c7422cee9e030630c5b3417aec9d913772d7867d2058ca5819feab37eb2ab593901101bcdf0b6f18bc85fa0aab8146e44ffcc9c9c4dba51297ca7c66b1daa6be9601d0982797172ac8e8719ff663e664be618017dad6b415e6445bd0130fea4b2c5d4099f54ea9aa02e2cd4d53b35d6b6e50c12d0a93c60d87a5e65807f736f011a22cc60c9f01308faba09f6da9a03a84248ee121310bd0401a71dc3e7de602676021dd0cf0313c036c208f9d540301fa1700d6a265d1bab0a65af3dd3f76147018c23b96791608fce7b665f5dbf0831b2c0884e4d3e8c56e2f7602359c15013b667f8b3d3453010421f7818071197261338ab2055822cdd8b4d01a2f32e1f1a19159d809bf9e9b32f329c438e753c00a6249d2f44898704cc6c61d68606e4d2cf2c05fb1bd0b7fbbef52686013955b4364406b301c1814b62c5dac35decb6706073d16019706a2d7937bb0b3751de84f0a9601aea4c57affb2ec6aeec7530036411fd6f120e69f247750e74a174d87131408df06e608636265ad20272c3b665bb670192403fcfd8fa860dbd1d5d26e32c819b5b5d5878977edbc52355c39fac180faed0e68808d1acecc5942cdf2d99de2e52a8c32f61a580754e20d663f47cb5951c05c9dfdf3be78c84a7e01d12fc9e8f854ea48b14b03e824c4ba8d87e69da5440146d329ffd838f4b019df5f30ebb1e619238877b36cf53f431b4701ab34b43c46515369ed53d16ae4b4df8b33405bc835f87fbb6a5da2281c7e6e92a71f4116ec032253c7ea534b89e4bf99a60703e99f7fec834d3847ba4ea02cc365ae6ba480df6b9558ae72bb13830a984b0a0bd6db8601cd06c9ae292b5efff40579d3d824468e052660516bbf4401d94300f8a3ff665d677648c4e9a02ee4915ef8d68736f8f8a3ff665d677648c4e9a076da35a7b44a393b93a2707676fcf33a281db68d69ed128c9298a42bfc66962cf68a044ecda3cc4929b1d08212adf2f5501bb29e019ff4193dc106a11a0c7010b84b4cb76b73f998201c066fdf87db5d612cd04f0192b27b75d433cd71f212ac3cc68672729520bf44053af5e705fc6265aa412bf27051bb36049fcb033280599bc8155c9328780fa28d9204ec500ba930f04f4e1aec3f038a21ef6550c0d202b8fb5668efb9e803e6add4fd7d9c2753e053c08eb221fede6498664cce63754eda2eb2aed2c0faa3237ad925c78e896767765e40672235101b9e070cb91985806218144d0bf69d85e40b9011b8ce0f0ae1887fad86278112d1916636e2bb2195ac493c4482c576022ed6cd01fa6b5cfdadce4354189f86292023a73e3365cd364750400fb5f2a3bfd1f7a67e0214baddbad1b1363159285d5b03544831b69e22669f183b722a926c95a6ea865440a5877b8a4e4da968d9ad73773bc742cb4b02961dee293936a693047666a44fff494500b808d3db9935029598c73f0a63543410117edcca392383a8e7d3dedbb5bd68f34088ad406bc5c5a88a34e48055615e522edab797f00fb4c03ef84a1a38681ad1e7e55615e522edab797f00fb4c0d7186d5ac404f65e17223b57a6b74e245dd2406b0532424dd5568bb0d0516de7fedb231409185c430904ea4f8ab1e6775ea387450149f1563cceebd470e8a0133ffc609b9d980073f48d5700c3ae01721523ea71d90fc704d6d6f038fb272d440809d2b77e04a665ab0301f96e7f28f54c0c07e5b9fca3d40c1d4e9fe5145abe4d35340ecc05971f9aff63b9e648010e84ae7fdbb6f6410c03105770288a094fde806819d4043311a5d146f80f5c0ff24112090a547dc766819d4043311a5d146f80f5c080d67fa26d7e565c8da2483cd75d9ffdbc66cf0127e2965201c57643d5daba4bb4e6cf4a0c90055a7a658c35161b177f7389376f56f408a4039eeed24c7597e7ee0290aa33d032410b644f44373ba0397097534287f4675c01046c3e7d7435872f22d4ca69c359e8c5339a398c23daba8812fa37d6d79ddbd6b145025f46fadaf3bb7ad628a062a6b48b6902a641f43001fde0002072fb0cf886a78116a67ad72a47bb13cfc1fde0002072fb0cf886a7805fdd0ea098d9c4dba3a2ec51439dda72491676a606db4f4b429fe132d8148d0550e85d4e4da8a0193fff09cf32ac8e0fd5d50779e63f7eda580cbd39d79d5caac3123dc9c30bf2ab96a280ff10f8db48a80afa57bf1b3a8467600094b246240d142d0599e19e74c75ba88078153c6e6e851cdb7933b1bc8e3c62a80b10bc2d3c22ead2c03fe5d5b39c2556355e42c61980036800098000280000800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3817048780) (instOfNatNat (nat_lit 3817048780))) (@OfNat.ofNat Nat (nat_lit 3817051596) (instOfNatNat (nat_lit 3817051596))) (@OfNat.ofNat Nat (nat_lit 4922830204809152170793605581038503381135896220157134647678796232102569652443747101647672617961148244292133584342193081052208987915212379583405809081806771314351722927434308140300210599982280237137663253372949520467282611993135803816380913552541961492367079718152391014076674514051298307784481894088660197439316877128836072210875316222151308222094217760009899994916347940973417998587118006030330608357344173110376925164620456728138679217275954656412836080425034763797368611466261324922473328129689522921132086021912024888809915551215217961907117954744448094290876724976552861628516697865714432067028867018484552097588856611854097216093818087969596701913706115413104194945145555258200513948733980035801491402204758333465533859915172355197785412613942252761823265188441141966891538922945435315389311045321980717922948674807306066779849577387412949496606566703376072404464703855306525424493478869749120040113948440356588992957788140301692555811872921144514850598637646879444813397330185117084788526102994638310264908844292626575098246049350718368505634750097759010015503501789443254328108858291105798513041487300221953369144066350509216201524581191293323150105004124516861948179367579874459099570301056330061619455836101426482546170226327453193940918666162528225578007992506133077583466468032420558767730782910337950300593409836039486497696055154951608622717181778859625467089715993703231815795436693957619827518347428057366560139196999210403509490497420189656810392952030506108069433381085205065708238199300120452565883815783625453214389215211944950281419114858711250497592270251853780714706261332934782037672127633887629655100726835781667080937430731622493993150785899495735715682526778598678622379005792482698735980949103922610648385012997320288266709028619794075195499683977080473086590904186775119533987160435395408035775403705212638794344970532012737046470801713901643268938859977934218110483123932052077895709580979140582903440463528589792389268476142644456828408717794855219762359748948950389595583472450425362937374329058763087500175688359679010146284207406203145516581858731082616995774113630083809511393715401625644691965091270185506965324152335074502136101654937469434231825364878682641102793182558724539159645648307405792229719840041005113439674517467027320926964719127389707944754909658680787082575295379825856679212949572728563053290928972898864634098775342449113716530338879651501425316286961304029581762541798525201968907497749380123366101701906363286052378497891582584629179135158486858988662451968790049264358688873309746490274469400603326698228033096082360744532223778035020071227522206240250354474514465218265087467530833551926301674826089359202140439283722409707552219625505899257010103985911002993512921226204962589964116286352916229518569496336349772568031778109729572423580349222704699263175756591282986223560616749978887188834041865100664188749251295394524810228490692096290623979460092023161174506317663223666263505767279049038490690933466019999000087144492818302567412841099362097742371206207342508095409392385208762592432662275473409118818439988932118298467435372235985702275244828669975101161474718238636689774235144031154976727000375223927063560589864547996291340067310655675813762800579060581462654221873890998231484189565955942007846541582565937394858265802853324867110932422487518281970304284357442946152538936670059508857262711178284698850384814450894013128046912361271962068994915794795872218767575782805464811297655376588004859770983359874451841319434709467597807208751715361990175159963571210891861310780956788131371494374000447247446033055815298791224255904135187639764063975956699409810890709883744268158043723572233264847117245240059984896130310738159403991141682635184677740374492090489912170435999051834945314207332838665818793392831032134461726103978909245516688732074220545987671123016577861660992320277940185401618325231680379225368573769826954354459184591341137715272146119555662700548139333305772015137744729642768005516759456627330906903315738216994832025638849878273478417295486375284029024506352397793235211048016472037058063271247274374793083652440809760356001925891228405716305682830093298267801160177152293396078623966307467939966781521758267753188823054554759168) (instOfNatNat (nat_lit 4922830204809152170793605581038503381135896220157134647678796232102569652443747101647672617961148244292133584342193081052208987915212379583405809081806771314351722927434308140300210599982280237137663253372949520467282611993135803816380913552541961492367079718152391014076674514051298307784481894088660197439316877128836072210875316222151308222094217760009899994916347940973417998587118006030330608357344173110376925164620456728138679217275954656412836080425034763797368611466261324922473328129689522921132086021912024888809915551215217961907117954744448094290876724976552861628516697865714432067028867018484552097588856611854097216093818087969596701913706115413104194945145555258200513948733980035801491402204758333465533859915172355197785412613942252761823265188441141966891538922945435315389311045321980717922948674807306066779849577387412949496606566703376072404464703855306525424493478869749120040113948440356588992957788140301692555811872921144514850598637646879444813397330185117084788526102994638310264908844292626575098246049350718368505634750097759010015503501789443254328108858291105798513041487300221953369144066350509216201524581191293323150105004124516861948179367579874459099570301056330061619455836101426482546170226327453193940918666162528225578007992506133077583466468032420558767730782910337950300593409836039486497696055154951608622717181778859625467089715993703231815795436693957619827518347428057366560139196999210403509490497420189656810392952030506108069433381085205065708238199300120452565883815783625453214389215211944950281419114858711250497592270251853780714706261332934782037672127633887629655100726835781667080937430731622493993150785899495735715682526778598678622379005792482698735980949103922610648385012997320288266709028619794075195499683977080473086590904186775119533987160435395408035775403705212638794344970532012737046470801713901643268938859977934218110483123932052077895709580979140582903440463528589792389268476142644456828408717794855219762359748948950389595583472450425362937374329058763087500175688359679010146284207406203145516581858731082616995774113630083809511393715401625644691965091270185506965324152335074502136101654937469434231825364878682641102793182558724539159645648307405792229719840041005113439674517467027320926964719127389707944754909658680787082575295379825856679212949572728563053290928972898864634098775342449113716530338879651501425316286961304029581762541798525201968907497749380123366101701906363286052378497891582584629179135158486858988662451968790049264358688873309746490274469400603326698228033096082360744532223778035020071227522206240250354474514465218265087467530833551926301674826089359202140439283722409707552219625505899257010103985911002993512921226204962589964116286352916229518569496336349772568031778109729572423580349222704699263175756591282986223560616749978887188834041865100664188749251295394524810228490692096290623979460092023161174506317663223666263505767279049038490690933466019999000087144492818302567412841099362097742371206207342508095409392385208762592432662275473409118818439988932118298467435372235985702275244828669975101161474718238636689774235144031154976727000375223927063560589864547996291340067310655675813762800579060581462654221873890998231484189565955942007846541582565937394858265802853324867110932422487518281970304284357442946152538936670059508857262711178284698850384814450894013128046912361271962068994915794795872218767575782805464811297655376588004859770983359874451841319434709467597807208751715361990175159963571210891861310780956788131371494374000447247446033055815298791224255904135187639764063975956699409810890709883744268158043723572233264847117245240059984896130310738159403991141682635184677740374492090489912170435999051834945314207332838665818793392831032134461726103978909245516688732074220545987671123016577861660992320277940185401618325231680379225368573769826954354459184591341137715272146119555662700548139333305772015137744729642768005516759456627330906903315738216994832025638849878273478417295486375284029024506352397793235211048016472037058063271247274374793083652440809760356001925891228405716305682830093298267801160177152293396078623966307467939966781521758267753188823054554759168)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece168_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece168_q852_oai
