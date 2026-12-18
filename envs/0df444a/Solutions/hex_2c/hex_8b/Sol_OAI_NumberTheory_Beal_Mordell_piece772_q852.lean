-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece772_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:52:11.012353+00:00
-- url     : https://prove2.me/submissions/b2cba17e-3cdc-43d8-a3c5-2b71afb03647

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
private theorem piece772_q852_oai : Chunk 52894975456 52988976552 :=
  certify 0x4239e9039a46a9e87ae3815533ce0b7136c2815c5003c8a96d1bb7e4d0798a065658073b44e78acb5140d34d53be421c28aa18603c3b301ed9d9b7bc3f020005dfffee00065fffef316bd679216d61a10265818d3233c9a67da58b7c503ff3b9afa641f4042618100034ffff500034ffff29b19d6d6fd01c263a472c03d6ca23c89ae5db63d8e033d1307cba75c1b0f0f240cc6573d559296f3fc8d9607fb333e8e015eebe5ec700021e456cc17803217e38100036ffff300038ffff06bbea5f0dea0b06e4f1c0766a786f7477476185e481a2fef02cabc78ff0bec90339a67f2e4753de1e25920791e4ff5ada217b0131408001d7fff88001e7fff7cdcc297b55d86b663e796019df3759685ea3aab040dcdd384f58790ec9677668100041000050004500010ffff6fffe10000f0000d0000f0000ca9628ff3ebae0f64d4501711c5520bdd6dd33246581000170000a6537971c3cca5a942152c0d5876b4c49dd372a2d2481082f7e8e79f8ef33bb1c0351d2cbe1e1e599d435e680b116c521ccf8352727c90372b536e96b796ea051920618cb6331d748ea2bc7240a7798530dc2854a19fe4801e4fc71fe9efa9729172c038f866a55dc8c7984ee96040009c0002a99bbeaa560a4dcda47240800178000543301968b1151325fe28072efbd651ba1844e8cc9017d7b2bd87176843d099203176a166f7cee908b04020be3a914c31d855362804da0acd040f615d83c5037d59e283a5784fcfb8a04000cc000218efaf0a467e8664447240cab4c89818cc67e2d5e48035ca2a7f90413263dcc900c4f0d8be2066acc1f49201398a1f14844eb4e1b4700a23fb57f49809f151238062a18eebc4a17c4bfb1c08001b800049fd6e9ca752e2e63062819b1628e4751ed9f355490287fbcf6fc82f864528a012d49e55f345923ad31408001c80003d664c4d624b7ce147e29607589e3911c2f3c80236cb035033d3e527a7c2a24f920681a3b5b734c8c36bd1408001d80003dffc4e10bf29a15df4e4804dc6cc73ba717ff38072c0bdb6fc157d216d46816480cc895c74aa8f6c9ca1c900acd2c51eed5c62964a3818d1b36a69c2a5a6170c083379d5e142cd517602f5c4b107b07789d3c303e59b918841e2c60ee1809d4ee3f2a37f68d0ec502dd7d33e3907d010982040006e6f9faef592f4030e572508bb67adab86011bb1b77cfeb4b0f70400861f402f66e2ae68e8e017b0295c1475294ef0408001d80009800118000680004800018000f8000d (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 52894975456) (instOfNatNat (nat_lit 52894975456))) (@OfNat.ofNat Nat (nat_lit 52988976552) (instOfNatNat (nat_lit 52988976552))) (@OfNat.ofNat Nat (nat_lit 463274688511035098375476669987723142200867788459882751897781415389387843386414855801199935115863442750018789786680753120263036603470183785889191880473064631031994600650621065754421134554584193208226990473282932323252523792664804545249559095149203578562056703547797017297898098069399103375102482335767325839270028213938720163899387745461665261041770267325476906025389521710392170803468588204211733703084375538909266360893230029157519264298770130186223620496279617198691778217209677650767911963914130894788999044279171601004150416372833976914889162416615870059737285052755696504026806273518924060242870576124175881909154424346822525029980440111458662280049924592342176553217596159239010752642217845622237064720748811056469342135559842837636209077051727326859626719413571395127490044911334739267372924183676337825161544603207047936914577625963989806833682641136134636621953049404369451446116738190029283452771568855757383097185554932031262584076375778775675045262205633860381329870461566913924205387221810886734889728864548585405683044756446995492300347800869261538421580149756222790911698523197880550542661223095888027495834081540822826926236798043763148452350966654764813016502846946199354704678304015023831661672656838357206947780737102053294678725930360212198363972533212568891711082035865020917577943765928290066199642132453291957161582619216276336069305223763127694284762681340543600991022593835170020093751739479612405022710166194518566656949831158786116314284369182939618927655153659066922082740511617275309977945586659637349143879347855209766690847104137904539757023659155007027452763486748773841682701895347477364186561075753291027276719392261619736631793228180648575300746004421625623667304466103044142185419186554925995956768509505883005852688768407893111975216048539783254483352658129978293557440234856178451141879554174935886979965339990588412094110782510294365287228474394823560794876483121137018581399489464596846855521831131787159879440625496550400415612141997141474565100741998932045234097626560635798409660318328450989210152461789290308689428994997576704701599886908701930422797997434779724361414617379939323408421995065443675127588647949539424509829049967181837) (instOfNatNat (nat_lit 463274688511035098375476669987723142200867788459882751897781415389387843386414855801199935115863442750018789786680753120263036603470183785889191880473064631031994600650621065754421134554584193208226990473282932323252523792664804545249559095149203578562056703547797017297898098069399103375102482335767325839270028213938720163899387745461665261041770267325476906025389521710392170803468588204211733703084375538909266360893230029157519264298770130186223620496279617198691778217209677650767911963914130894788999044279171601004150416372833976914889162416615870059737285052755696504026806273518924060242870576124175881909154424346822525029980440111458662280049924592342176553217596159239010752642217845622237064720748811056469342135559842837636209077051727326859626719413571395127490044911334739267372924183676337825161544603207047936914577625963989806833682641136134636621953049404369451446116738190029283452771568855757383097185554932031262584076375778775675045262205633860381329870461566913924205387221810886734889728864548585405683044756446995492300347800869261538421580149756222790911698523197880550542661223095888027495834081540822826926236798043763148452350966654764813016502846946199354704678304015023831661672656838357206947780737102053294678725930360212198363972533212568891711082035865020917577943765928290066199642132453291957161582619216276336069305223763127694284762681340543600991022593835170020093751739479612405022710166194518566656949831158786116314284369182939618927655153659066922082740511617275309977945586659637349143879347855209766690847104137904539757023659155007027452763486748773841682701895347477364186561075753291027276719392261619736631793228180648575300746004421625623667304466103044142185419186554925995956768509505883005852688768407893111975216048539783254483352658129978293557440234856178451141879554174935886979965339990588412094110782510294365287228474394823560794876483121137018581399489464596846855521831131787159879440625496550400415612141997141474565100741998932045234097626560635798409660318328450989210152461789290308689428994997576704701599886908701930422797997434779724361414617379939323408421995065443675127588647949539424509829049967181837)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece772_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece772_q852_oai
