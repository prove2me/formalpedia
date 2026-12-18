-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece265_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:23.922485+00:00
-- url     : https://prove2.me/submissions/63d34e0d-cb1d-4234-831b-6f1a12be2450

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
private theorem piece265_q852_oai : Chunk 7680459340 7685259612 :=
  certify 0x67c622058a2b488b1a63814cb4d1f92f89f102fc09c8b1a03a88158bc5d8e0603a4848ab781b37b33240ac294b28b698d6eec3e4815df50078f55af56e33f2c0a93e64e055b6d01e8364816ce04f09a9e4cd0d68c90396b86ebada272b7c13920524b3d20504030792c30241aaf2c85cbb04d8b8a00e120ccdda19b22d017240801ce801a7801fb801b6fc7ffc4463cc1ddcfbe48113dbafa31838d4793dc902ba126092f929f37e7238160502791d0d16fcd1e7534f258155f42e40c78c67f43bd93c080208801c580215801d5b1074a01a5e91501a0366815570a788d4491402f71c09c8879233290841022c59e04f34913a874da8d5a779cf026d7dd40c8a06c6d247b67819df31743793e5d5630c0a3904c2c8a9b973197d960577d9be96df732a9c15cb02e5d0742159ad033bad920528266ac6b8cfda9d1b240940f747b58e6d9d5d62807fb59109c20d9f6bd02d4aa05835970198338a055a04093db15d1739c302a4000a06de449f15e181ee96eb11596613aec098c9f49a5d95ffefd62815a0b8c4aa9ae42cecc502dc179cdf1ea1f671f8134836d1bed525e0891c902819003bd2856be335a658170745b01a7f32841bc502ce06dbfba624f4fd9e38146b4b15d8b09ad3e27ccd02c59060a96bcec2d6cfe5817162f8b3b6258b774372c0c9af256cd7bf75fb1864815071e4fc6a4d100cb44cd01f8db0635ee486fd6b2e58100447003c900463003e757ef6fa3f3979f407c593c0b1b832f54756413d5fe2681543649428e6ad716576cd03073a88e05d63e906ff2580e9cde5408884e7ed21c90270f7f239cd01f271eaf9a01749cbb776177001cd140aadca117b6caf93566d9604e99c19f8f60eb1bad4cb02725247f7793f30aa3a3815ddb63bfe4bee43e0c502652f9f9a4cdf622fd8a073ad0bff005707f9bf02831fe634d9c0e4e298a0545f32c11f187bb89cc7029a56ac16d99b4661d5920527f63e3bb3c4db451140ad5ef9675773a15908e4819e4860c0f24c5c0ebd1c0aa28041f475a3ad5bd1960567609659faa014be444b02bf210498ea5093dd813a60bf4ad51f78bd2d32c0c92ced7a9985fc1ebf64814f5864000f8fc8ea290cd0154d5e488b30a20fdde3812af5fd23d76f6cf79e6cd02008fa0080e009360084abb1ccdc86d364c1061e58133d3b3fc501c543d531c08025b802407ffcd7ffc380002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7680459340) (instOfNatNat (nat_lit 7680459340))) (@OfNat.ofNat Nat (nat_lit 7685259612) (instOfNatNat (nat_lit 7685259612))) (@OfNat.ofNat Nat (nat_lit 5978857898992159515107401028915940652521417346311337908001434112901035136763026167403578232704454839879138063131725440277698569135499556490306861614371573656100195017054536423042899123967447845353165950357639036226034205678192514984131101560894462510418186247510842290907193781206009776582126772412405581577844834748547998281488514739849652483814018572616124337953571838319308788990362893071501759458650938506544885180842956199690138707260894044193792489057140146682974827115614435579595826113888495892665011608134843898784862527105378300240943542372432134466245659374726675338070170200677678913313322401886723749963381708999983362395287059254027747111034027415757680917350800158880130044711947554661041068116912554903677332385018041452653900618479322007397274251074821657744345551376678499988091432421749709021165997737145488470067593583971667778865848203982624444286824338655231420751582953795850067441808718375828220397859769279723767985602374263152890598495154777850868785294327689081405274272636355302807407340344495663523822330017178940518113625661488829309295962615066184263637497644268702991414507949292983870906962814757147493535264625066485471172775944710386601589654065603951790703504130167413745398608503076732139496273971098951277456004845697186828167529401050069672414919594016773677223036029142646430163150289649089489797815039737726740095923229189002459615472446112690509649076081145912699477770854220299234087453431233193491607642269697191064745031835874132763744602887366282514255327149355373881480194266711387690779187992697381187356871801408290162093866662811585905695327720805521246390248222007929030577255454601749834944476229661010115141187747847444379744122883789405749238273869979199260114030891861769081838370855556192390356069233356898566148862853750311603352399418924955386196415282700726843673373859072547150906454612036456190021443895327310380145203040414149567765850983774896090696184414019573792468339630761173959171631235435221946348723587079705778942951708191141261694576628949969285971320783773993074343788494260966077217985836625457167194896713098604146327553) (instOfNatNat (nat_lit 5978857898992159515107401028915940652521417346311337908001434112901035136763026167403578232704454839879138063131725440277698569135499556490306861614371573656100195017054536423042899123967447845353165950357639036226034205678192514984131101560894462510418186247510842290907193781206009776582126772412405581577844834748547998281488514739849652483814018572616124337953571838319308788990362893071501759458650938506544885180842956199690138707260894044193792489057140146682974827115614435579595826113888495892665011608134843898784862527105378300240943542372432134466245659374726675338070170200677678913313322401886723749963381708999983362395287059254027747111034027415757680917350800158880130044711947554661041068116912554903677332385018041452653900618479322007397274251074821657744345551376678499988091432421749709021165997737145488470067593583971667778865848203982624444286824338655231420751582953795850067441808718375828220397859769279723767985602374263152890598495154777850868785294327689081405274272636355302807407340344495663523822330017178940518113625661488829309295962615066184263637497644268702991414507949292983870906962814757147493535264625066485471172775944710386601589654065603951790703504130167413745398608503076732139496273971098951277456004845697186828167529401050069672414919594016773677223036029142646430163150289649089489797815039737726740095923229189002459615472446112690509649076081145912699477770854220299234087453431233193491607642269697191064745031835874132763744602887366282514255327149355373881480194266711387690779187992697381187356871801408290162093866662811585905695327720805521246390248222007929030577255454601749834944476229661010115141187747847444379744122883789405749238273869979199260114030891861769081838370855556192390356069233356898566148862853750311603352399418924955386196415282700726843673373859072547150906454612036456190021443895327310380145203040414149567765850983774896090696184414019573792468339630761173959171631235435221946348723587079705778942951708191141261694576628949969285971320783773993074343788494260966077217985836625457167194896713098604146327553)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece265_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece265_q852_oai
