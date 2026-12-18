-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece200_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:31:45.182032+00:00
-- url     : https://prove2.me/submissions/c3c94081-963f-402d-874e-03f0228ec899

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
private theorem piece200_q852_oai : Chunk 7524236912 7528936400 :=
  certify 0x6653b9c3cfac5052428a04d11e5b41ec316de19c703392aeb71ead8cc4821812f36d7f2617443cf745025510daace625b5f612381248b8f1894f850757532c098bce417c6746a16ef496050b1660141bf950c37613409a985634db06e59b596a680a09b853d18eff1fb2c4902a7b088c87f39f6955fe9a040160c01544ea6811fcd9f83596e4f34067d56a1fe8b14f005f8e051ce548d43e2f3e00e24b02a50835c19f440e4c959204cc449e07b351b1032bcb024868ea43686dce5b963814cb207f6ba0b239eed1c0a015fa107f3f2aea068e681028d4aeebe3a523963c902b8599780cbee7d5c22e5813f3858c49a358ddd957cd02b55a8ad94d8bed42fd59a0401774015cce424b473f68e5c16914084ae506ff7a1f23196281005fd005972ceeab6cfb4df07f90913c0c081c9054f8209f49f648146143fd1bdda38d09c49024ad608307504a3b66a38114b223e46d4388dd74502d7134b7ff7880737a1812fc04874f618f6a3c9ccd02a157ade76ec321ac3a3813f8745b1241280657cb2c08030f802dd98db976a4b98ce5a45aa9e04da791b09dd97e0f7876cf02ab891e70ee0ff168fac9a0490523e651cc8024ed4cb025019c1b1983394346da5813a862ea706d847af270cd024b6e082578a21fd859a5802bb5b54c3f2a92dc09933f87c0581b5e24064812943ccb6c1c7b2a550c095b22d0219e1dc57ee8e05b293049f7975735243025e79dac5c569d01888a041142a5dfe60a7b797f240f4f7457dd14ee14a88604ed9132efd9e33d0fb57340a1a841a09730233f63c6681483a2c876aeeee785bfcd02849e0f844681e83a82d678143098efb76f48beccb04d0200c8200bbe6ca565437923fbbbe5e581006630060353186becb3defc70e9873c0a68c8826fc10cf999e8e04cd1ade5efb6edcd3a3d3409b1b692c1bf4bd5a0a79603f7d9df0fc38c4f32ec70251112691bc756cc561a9a04eba931487a1e4abb9713409fde74bcae3fa811508960581e9c067c8ffe22843023a81ef8e64e32e2fb238140537e7bcdd65f7b5412c08acd81566c85713766e480fe1c016735d02d12d31c09a27ea70360dd941e2496049de35358f8275ffa5f5340b3caf5e44b8f8749a4f9600d577ae558ef1456bc30296d434521c93b42630a58111a88cba383674227a490200d0a00c4ea85502554798f9f52112781479aa6e2530f649ac11cd026fd344ff5d029f53f7d9a055e49c14db859d41ff04b023f51fe222e47420437e581304ae76da745dacc49e4d024341fd33be2296428b9e781006a70064b46f12e47fa1651c0c11c0803648035a7ffc27ffb8800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7524236912) (instOfNatNat (nat_lit 7524236912))) (@OfNat.ofNat Nat (nat_lit 7528936400) (instOfNatNat (nat_lit 7528936400))) (@OfNat.ofNat Nat (nat_lit 7938843744391091574851451848915519317005147166604911676531652415968763637673380914877376291453877350434836965996542632630150886846879052113366738490276123304473299266919423134424221385065132121200338143372267377404017139671457328193969029731819023230657157407954499202936025599773872306781655631254817611003594960474411484287962686392181972834640556186775708214430303864924658338380189815842471200961564450524805375312247088711276707947253065433285313999028579940016755300396042145440916441448182581120920221081289326566540691185839068885240520657478203910166059743842439272346168150573490692510579483370526030196998274636010675892388177167224216411105818720990526919514596614083784856732300811370323319904059883246849950004696545697862998729814697433375552831203970451898326032930774258895868741087845544781765282867151948530592026339902399936458637727256826502330479549946854680187349957709543085755218611287139861053278072125696936830055281530767920783784825742017035504065046753064885437553429814141142498591114539753608223411423478677629863733886450466126051320923135822968097201435596217580393645745158064762480752119732616805100761890559570457512255943571459549448894959285875791078079788718281739495107896487006658304340008547588093310862083491608320044950526875417211823080198338893492616726786776779194041543219351753133898196501561954530511705664317356374069289818130993800638886126311324540063002613654241913404516990189189081947783859016803678961571475187330086085961009025842919455987974614444162065534626692795671497009577603175333666002099692796223843801904287167656317521144750918218170809115378823086987959063447140508543431974378456848833515942586286231376439550012360389366332236110165754207770205322361173331515037963551017476369849095981691192353876862395938899501887806592676023590963696105144876844883909861398121345438448974130917018872104627421498441050548510251483567242775157327921317598771749507214337606093075959755363863378425743051478759981236628406115090939143799604816871957398608196352610134778290682163220632802747117952603388104182655944209525784475429190604959763265926169865609501159707251552816793821862806150371726079064301551352425747419647518473395684907964332259694531261113959847869176992399193842944839707998340187479968352345322292189057000847930704587006672897) (instOfNatNat (nat_lit 7938843744391091574851451848915519317005147166604911676531652415968763637673380914877376291453877350434836965996542632630150886846879052113366738490276123304473299266919423134424221385065132121200338143372267377404017139671457328193969029731819023230657157407954499202936025599773872306781655631254817611003594960474411484287962686392181972834640556186775708214430303864924658338380189815842471200961564450524805375312247088711276707947253065433285313999028579940016755300396042145440916441448182581120920221081289326566540691185839068885240520657478203910166059743842439272346168150573490692510579483370526030196998274636010675892388177167224216411105818720990526919514596614083784856732300811370323319904059883246849950004696545697862998729814697433375552831203970451898326032930774258895868741087845544781765282867151948530592026339902399936458637727256826502330479549946854680187349957709543085755218611287139861053278072125696936830055281530767920783784825742017035504065046753064885437553429814141142498591114539753608223411423478677629863733886450466126051320923135822968097201435596217580393645745158064762480752119732616805100761890559570457512255943571459549448894959285875791078079788718281739495107896487006658304340008547588093310862083491608320044950526875417211823080198338893492616726786776779194041543219351753133898196501561954530511705664317356374069289818130993800638886126311324540063002613654241913404516990189189081947783859016803678961571475187330086085961009025842919455987974614444162065534626692795671497009577603175333666002099692796223843801904287167656317521144750918218170809115378823086987959063447140508543431974378456848833515942586286231376439550012360389366332236110165754207770205322361173331515037963551017476369849095981691192353876862395938899501887806592676023590963696105144876844883909861398121345438448974130917018872104627421498441050548510251483567242775157327921317598771749507214337606093075959755363863378425743051478759981236628406115090939143799604816871957398608196352610134778290682163220632802747117952603388104182655944209525784475429190604959763265926169865609501159707251552816793821862806150371726079064301551352425747419647518473395684907964332259694531261113959847869176992399193842944839707998340187479968352345322292189057000847930704587006672897)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece200_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece200_q852_oai
