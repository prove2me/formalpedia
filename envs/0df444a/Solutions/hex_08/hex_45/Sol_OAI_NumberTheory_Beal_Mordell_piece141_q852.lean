-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece141_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:33.39269+00:00
-- url     : https://prove2.me/submissions/9d8ee17b-949c-415d-b76c-518a90302df9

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
private theorem piece141_q852_oai : Chunk 3811480584 3811650928 :=
  certify 0x6e0cce2505b8dbe316ff6a2052c263b9b2d1373cf4066563090df5260c9b8296048a16b6c0b0cbb36e2c856ce3e574fc2818d9204d8224cda84d7228471406cce2ace1fb9ec284bb786ae055fffa6799d8a82e3e6b45f47c34d5b742d515e8814c1b905b789aecb56e07514cb2948e08ba281ca33fd74469ad926c75ce7588234fb7e29e063bb627d7244f897ad140a3bb3103567cf469e813c2a80e9364c85ecf3360d56dd42a92799be35058379cb56e055b4d62e07a8a180f4d03f484b4207a4977745241be91a654f0d5d49528cc156c60be0b250b8156d358b81ea28603d340a085df9c31196637fb9e4dfd62477f27e32c0a500d6b7ef72e39bc8605686b870f406ea531587d0d7603019d5abde7711f8021d8dcd40785fe4f36837c4073115c0de2f2ce87da7b65f4e37eb6c0bb175ac59978d3562f98701e8d5cbf2ddad0d73c58dcb4df36175f1c018dd9abdc2946968502d0a066ffc4de24cd0397e43026f8915763d8da1f41526a9b80f44e440cf5a0420cf49e6e6ef4fbc32928b2a49a3e11ae047b63cd1a59109fbaffc181e0c0a949f3e32e1d4b91bac4a2afc16525e60253dae6237b469e0782fb323d83166184f42b72380f23c1e78765caedc0da25bd343e6ea5729a2819d94f1cd1de88a93d0005c9bde59bf33b7f88a0617094b69641c482f40ad162cb888786cbcf55d68d5f38f3720fdc1274583daa6fcfbe442b3069f12e5962a815ae259b40eacab4e8b0952a36932461ee82060037a5d7e7e2784f40a9ba623b5cde1421dcec22af4271e81feccd38fd689bef1cd455ac1d9817de32aa0678ca9ddc6bc84d3aef17cd7f24a40e1cbbe481c3ad3502b2bf55b2fc09d075bae0a73c859e738feac4ab72fd094b4bdae2a881ada89d27d11d584d783ad7baa05787df9c94e85fb6eabf779edb794aaa905a381740a94de08445b13d0268886dd0d63f4266f01a7bfca7e1c8d9a3bf716437eadbb3c4c5f50c55deaf516eaa0573ece9f29a6b536ee02f3baaa7d7f039c2de9a0693dbac95d726f037040315b69be3d56e63ee7a481695be9cdcd3d3a254102bd726a8ff8734b98dd9204f063d7ac8eaf86d971409d81e6d949cd349d7f90d96ce66ccdc3abafa09d2d879e6c6b5d44f0345a5aafe2951cae01f279c9b7bf1b0d3d865fe0eda58b4319cb0e9e03f9dd6b03b6a64b3b43035a3418bde21580ecf199a04a35c56ffa96f5665d1409eea8e3b37f9cc4e2628149830e2c399ab60a6b428b5f2b8e62b2bbdae50602c8d5354c5e2fd6aeaa77aa2d8ab6402ac10738f0da5deef19a909ffe5e611143030c1a395b08b399804e5cd7e7181904c2fc09cf6557eee5553bce0af26ae0e13f5931e636251c8e9f6c6dadd78dcba646122a4442db6053cff79b05ddcb8bafa4c273adfa8539d6fa18112a33506b524c291cc502e05f82e4cb91222b68a07663591b9781693702a1cfc524fb451d1d98a06f8369fad37925bb0514080337f1c081276434d8e04e078ebbe4001023b03a98e705f743b18d282045a512cf3dd44f3702906db79762e6cc25623816860daa5ffbfbf6ec08daf4076da5ad55c2a8e03123b3af079fc0ce4085e5cca3f527d4fb686046b0a226468f37511ed240fdc1e434bd2032b842281202767e983643db901fa19059e34e3112eba92017f9e774f65db9b205140a9d2efae498724a7604f845194ceaae7d9d9724068af90a32f995ef5e81610ca810398ffe60b349029d91e52c4b836ea7a0344f8aaf363fcb0cd8b2400f5aaf3c6055bf5c802476965371969b3374500c54867d0756679122a380e6444b313b75aac9af4902ca2228fcebbee67201fc5a7e44444040093924057be2ae4ec01e0aefda48151d348561fba7e2d7ac901a7eb69e45af635d7a066062c86974bdf4ab75240e358a2b1e6a669a80f9492dcb1b3e6caa4949017bd0c16c0cc501dd81f2e5da06620080463450366f9fa3cd24eb89d81502970d5e9d1e83029c9000e9aaf0372bb7374ca380ab87a1886ba4366d2c50280c56b07e0f01db7a049ca0b2e7925f784591cb0371606e3a76c273d84a3814a918e97c38c9453d035b858464cc5f6340c992053e0f562bf0e6c402f87c36b0b86c302a1a4813440875f4b2bffb4fc0b19bdbeb4c7a7fb0f58e01c02d591e097f28bb00d5d5f463615ff0f90e920448d109937685345f4ecb020cf89df236348351ee9207022faaa567f9533b0299302f4e795651d927a58064a6654ee7db25373d1c094442a62027cddbd6fb9605232fa2b86879bdbb012d12bcbfb639436a82059b93e5b446d7cf3b006d1941ff6d986f7124920627b1641889b6d4cf406e1a6daf3c3436623da481156b22b60a8f6093d0369193d993222745d789206df93d4fbc50a72bb05240800947ffff8c0994bb3fc80dbf8f0a680aee7b3250e844d7dc872c08019f801897fff07ffed800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3811480584) (instOfNatNat (nat_lit 3811480584))) (@OfNat.ofNat Nat (nat_lit 3811650928) (instOfNatNat (nat_lit 3811650928))) (@OfNat.ofNat Nat (nat_lit 31822130334381608024777607659773530436138530387589483038405653019997103321047729518955968414858743026967595467598172213504644035596580350043941848146777935367826362417085634206265772943703486190583903966663396455767137971651523035555109429599810434971843266449010084273891423377500826941590908378356889283888198275507053973534052781309521966157524005416077109444799687323367709088419778866748786725603658397257889453546741319375847271487527419702884653662602520219943106084724689296574157801922845233803029298229197861800590600506390668489495567638978959982693376830711559346921636538018266118911130278548737989920220206997024170426914330821522571558512499468894521469652564469893881571723057969337747565594038995681513476865225378525849964210584212454366555286593757246111636847424393467040859580418523573214463368685272642486160997154530171828208505143484725533455632074156567637513750827554726284874485402028387135413711438616862464375169958556829634998678556745864723706131289882709439450896371082864380221806497420387739886655035510394825092005792447507711193705417263030574758241932039311783412649075006788469966072876089114665711515902136784683207594185165162366173911239412726173694291245013132478260156627253924719251004350503724787911712202541538529747350794059925436993537245442234733789654993199030763457433955049920449608412632112456173669620491171005312557011167724469513819785860631244942053732848094984750019347457553467702464102308540511507979172358848423675863479078551897879697763316514393107821797126121433855350919258666471739509213993930194722556811658847787222578334701207080513229522613766973728856493361265187166328868752168769415543659073514411817529801160656017450973314975002719597672367692890985280292108969725141958232977395036061712901503377256386820095263576753549369349633791497209816421278517920474592782409550361524077216979292418745376466111308003436855794341041530353201280159690370258440897656525637541859217683280975454930196776382083572775458186394082645251747179808752134667887812772105476119839122678587509114783849732389311125561970830962126726380863095966066318085475045626594328196324242930088839879765838160386896100620177029153537182674949035674111209116400307757808097117384378832731996642297555884119948435730693738088994029888089362131164608988819163430221648171721478490455980738908333212986998205028097001374251727466655154348819287697032692157657883354283361055663001023712431744512511114010046537097975084679436641579883217458902941344633190865052624533368023940590667400102780302124400892293489700470695270482013416473865725777220290934379268798180572130619973192591028784033328614671792863891402870626247876424528096486900169897978674980741697663317714299457146903714492847897913638468582412811882173920589614002887491093494635188615524194727588291707929643977798984487658559046164106271986355026070092826347952539516272715564780380747855231558144538451073140617254999766233105961786139365981605203478563128674763950873940589510266441435497900736135014440804365011722836085751801231044686929325950571118375492736841103311215222270427493500566923095164056207675500538845152779818724449580392332191756280094513931060065518130865104127858420533120937767937306310743700435193396171080445670204640748206592792085712746988430805185529001220640715738575416300914945430954316813430439263067411031431712916325081518683475991339804767882108091394312088151322672250685164927746613437121492212867920913512460343073898941024612767850293999934407332171035040147585209173362787457588880395276810777858829432382131610218789651586654311184480405034989452476220587894234165592238328319227641825732406340814291414178355457234819699145654691833937740914237460395101354444106974711033817788165963142300724551421542132653520625220373599831447303397918899432291777597768733792728896221611775089851302100051642801874014328887408519928654406753421363805547210274742645938361000038325654676670723218282310309353317390528709361290975550823095684924464177816809786540022774973977376059410988662168019955212185241375004984886175795190149897137193420322738732298462887704714514847043303096010827087090452678725486402512039507347465816983433034173141688511964401298908951748569908897026524898468353802240) (instOfNatNat (nat_lit 31822130334381608024777607659773530436138530387589483038405653019997103321047729518955968414858743026967595467598172213504644035596580350043941848146777935367826362417085634206265772943703486190583903966663396455767137971651523035555109429599810434971843266449010084273891423377500826941590908378356889283888198275507053973534052781309521966157524005416077109444799687323367709088419778866748786725603658397257889453546741319375847271487527419702884653662602520219943106084724689296574157801922845233803029298229197861800590600506390668489495567638978959982693376830711559346921636538018266118911130278548737989920220206997024170426914330821522571558512499468894521469652564469893881571723057969337747565594038995681513476865225378525849964210584212454366555286593757246111636847424393467040859580418523573214463368685272642486160997154530171828208505143484725533455632074156567637513750827554726284874485402028387135413711438616862464375169958556829634998678556745864723706131289882709439450896371082864380221806497420387739886655035510394825092005792447507711193705417263030574758241932039311783412649075006788469966072876089114665711515902136784683207594185165162366173911239412726173694291245013132478260156627253924719251004350503724787911712202541538529747350794059925436993537245442234733789654993199030763457433955049920449608412632112456173669620491171005312557011167724469513819785860631244942053732848094984750019347457553467702464102308540511507979172358848423675863479078551897879697763316514393107821797126121433855350919258666471739509213993930194722556811658847787222578334701207080513229522613766973728856493361265187166328868752168769415543659073514411817529801160656017450973314975002719597672367692890985280292108969725141958232977395036061712901503377256386820095263576753549369349633791497209816421278517920474592782409550361524077216979292418745376466111308003436855794341041530353201280159690370258440897656525637541859217683280975454930196776382083572775458186394082645251747179808752134667887812772105476119839122678587509114783849732389311125561970830962126726380863095966066318085475045626594328196324242930088839879765838160386896100620177029153537182674949035674111209116400307757808097117384378832731996642297555884119948435730693738088994029888089362131164608988819163430221648171721478490455980738908333212986998205028097001374251727466655154348819287697032692157657883354283361055663001023712431744512511114010046537097975084679436641579883217458902941344633190865052624533368023940590667400102780302124400892293489700470695270482013416473865725777220290934379268798180572130619973192591028784033328614671792863891402870626247876424528096486900169897978674980741697663317714299457146903714492847897913638468582412811882173920589614002887491093494635188615524194727588291707929643977798984487658559046164106271986355026070092826347952539516272715564780380747855231558144538451073140617254999766233105961786139365981605203478563128674763950873940589510266441435497900736135014440804365011722836085751801231044686929325950571118375492736841103311215222270427493500566923095164056207675500538845152779818724449580392332191756280094513931060065518130865104127858420533120937767937306310743700435193396171080445670204640748206592792085712746988430805185529001220640715738575416300914945430954316813430439263067411031431712916325081518683475991339804767882108091394312088151322672250685164927746613437121492212867920913512460343073898941024612767850293999934407332171035040147585209173362787457588880395276810777858829432382131610218789651586654311184480405034989452476220587894234165592238328319227641825732406340814291414178355457234819699145654691833937740914237460395101354444106974711033817788165963142300724551421542132653520625220373599831447303397918899432291777597768733792728896221611775089851302100051642801874014328887408519928654406753421363805547210274742645938361000038325654676670723218282310309353317390528709361290975550823095684924464177816809786540022774973977376059410988662168019955212185241375004984886175795190149897137193420322738732298462887704714514847043303096010827087090452678725486402512039507347465816983433034173141688511964401298908951748569908897026524898468353802240)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece141_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece141_q852_oai
