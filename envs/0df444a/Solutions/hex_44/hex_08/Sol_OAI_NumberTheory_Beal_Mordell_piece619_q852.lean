-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece619_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:50.274129+00:00
-- url     : https://prove2.me/submissions/42cfc2db-0198-4184-9994-f7f8db668f34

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
private theorem piece619_q852_oai : Chunk 31126056276 31145100000 :=
  certify 0xc0025c00109d2a535cef2a50dca5d4b0081e71df25697ad788204085240624342a1830400adf1848badea104e124807a6e61b6857a0f49b9c90238eb48111453a15a1b9201aef16d6b61171d0ffd2401a9f91c8f4b169285a280900ac6724bb56cc038f22251ba4d4dd28e8e01500d077e8e678b7ccc701d5b01c910b5601c38207617336cadb92d02f402bfe6300ef67630ee22819876dcc8d2902ff9c1019f1c7df885c9889461802982c4d354938f54c1032c279c4af6c03792820153d188232dde40570403f3848544bd608f138600bfbe408d091ef8cd0402d7706ec1127601d60804cb29ed82216c6c4c1020012e0007e0012a00071300897ad442003da92b9a009d669e2cebf14f0a22cb015390692e6d4097f4be380dfab23262e1398630c503359770e83153890be1807937230986465a7990c03f0141c1955f098838601556332c50d426346c5cb02ed06f344d0ea0fb7a01421e136cf9414b6aa23340d47e7de8aaa3ad5850a481430217738850085f5ec902ec28fd49e5e5fd77a1801020b3eff8a4d5040cc90001a56443b9572bdd80a0c0dc26227238d06d847860400244000d400234000bed39d8fc546402d170bcb0060955a39847ce3eedc6580020ad9640145f3dc60c90124f8c32225b14e203e380ba1d75c1e8ecf7c1eac9018180a6669f6b7c1df04bfc5011e5d8b43938cfeb5f804a112bf89d79f1b310c083861462735a601760275de93be4d1e671b5c7007dda53974c54f895f81f6b1da3cd987683c445009d950c7638470a5d8092f9e78c6dc28b2830c003a8ec1422721fdc86b96021901e22eb9b7b6e3d44e03ffbcd6e71ce5cae6807171d83f06646c9c4100e206f34fbb49e82f2a5fd9b200a61951a2fa75536f200112000520010a00048607cb2530f105ac5019206e07ffdf6162e1130d324035e26cd08d5ecd3d7e0379b61f08f3c7bf4f7140c329977ec49c5fac576480395229da171102f9d5c900df6b9de4eebd0f730f92017bdc99c44ce353cd5c70340ca04840902970cce380f506dcef3464da538c500a0224d0623cbb037a03ba35d9911bdc1131c30181818f2fcfc6a4d6dcb900fe133281c8c199dd81a3b566827f49460a4c12c01d889fa24358495309e4818f423c5c34f7fbb04c49034c0c0da037c1f772033bd7c41c5d9be0bbec703560c6db12d8d93d5820288a88589fe1666af40fcd1777dc9006a0a8860345bc8be0d2b276e402eaf79b580222454898e000893aa1b44c97843b140b0cc20688f875b6e0512188e116cdd56d9c3006ffae6687881c7a01065812d08f4128705ab49c101d0e47b4344698f7771f9a055cdde11759203dbb00dd8f3da6436e2dafd1b9a0281aa398aeea3e8004080018800128000980008800068000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 31126056276) (instOfNatNat (nat_lit 31126056276))) (@OfNat.ofNat Nat (nat_lit 31145100000) (instOfNatNat (nat_lit 31145100000))) (@OfNat.ofNat Nat (nat_lit 136661862387037724485970190460719352000019289423746175073182172657676597474678426653250911015954132602463316435077085519615151514650734106061367663876391631285150480342914371152636945262250920950917978405276433772151211683824685304682918905232633450791160536372285873863416362831722584950496653512875150294227783367389230982818339205704747135562923017708380732049970367970039778875556315088093874374699908612396687554753735183039215643199090882545505232011229658873942078896841820611360510932305724937362283972460458335915519837234187003430487052516370835593988026142124196380779432385309887198907017720271953950319658950540201804751996876425968440635646010423306055907817382239269254589478388460915012999813367303103656214656175030604006720634340242889505045345363215311308376950161547517113725627345567342576152425550492321189354692305753960593171285902082548169110394214881629357591224533738709573237667212531586274200803439982658501070535777494466947478864921682552766479094949325012385669107004462369894960740846773425389949567802423153187728292115400300765050288756785726659466746634105285437929679353712237935329001328872359314419454085418216326480984112072539836758269169947083528888932014212001467904215279442228271432525845135836495757196731731355285209925702848194441515980782696275026062407384918912312390008078169991667756437528402917516160582327483859956615245207995313027277256160448154802347870106377487184323854501691858543308829121080110611314822006831347625487915264665741652427854516029412121726440704158113179953167265074509621452929115561116873486337735679892687231466432120526438930994066980738721699260238854771987998720144486115713754950660508309294043059661234837715210259682109555011877453216031342213109203130756779320859797091585840238779942615429795054877278823726490456083209132702873763738924334976379499166789405611134361061165966219187092832145515706315072479743145919361346114078974400069909736322557481332844970218245185827948611719651063296134449582888170937224954281185871145896532494137183862578803943272097633807118109807362400368500017774426196855707135726834690212928409528016306560593653036536030806818874327843350738179265251745519646611690648794400052276585208483997788264150433069656603162866968939865707928513458836705780348891298345456996378189574787245155830096485044089711158914240966186432568070106713029009518186140935327696433947523464332478028561185460444463111) (instOfNatNat (nat_lit 136661862387037724485970190460719352000019289423746175073182172657676597474678426653250911015954132602463316435077085519615151514650734106061367663876391631285150480342914371152636945262250920950917978405276433772151211683824685304682918905232633450791160536372285873863416362831722584950496653512875150294227783367389230982818339205704747135562923017708380732049970367970039778875556315088093874374699908612396687554753735183039215643199090882545505232011229658873942078896841820611360510932305724937362283972460458335915519837234187003430487052516370835593988026142124196380779432385309887198907017720271953950319658950540201804751996876425968440635646010423306055907817382239269254589478388460915012999813367303103656214656175030604006720634340242889505045345363215311308376950161547517113725627345567342576152425550492321189354692305753960593171285902082548169110394214881629357591224533738709573237667212531586274200803439982658501070535777494466947478864921682552766479094949325012385669107004462369894960740846773425389949567802423153187728292115400300765050288756785726659466746634105285437929679353712237935329001328872359314419454085418216326480984112072539836758269169947083528888932014212001467904215279442228271432525845135836495757196731731355285209925702848194441515980782696275026062407384918912312390008078169991667756437528402917516160582327483859956615245207995313027277256160448154802347870106377487184323854501691858543308829121080110611314822006831347625487915264665741652427854516029412121726440704158113179953167265074509621452929115561116873486337735679892687231466432120526438930994066980738721699260238854771987998720144486115713754950660508309294043059661234837715210259682109555011877453216031342213109203130756779320859797091585840238779942615429795054877278823726490456083209132702873763738924334976379499166789405611134361061165966219187092832145515706315072479743145919361346114078974400069909736322557481332844970218245185827948611719651063296134449582888170937224954281185871145896532494137183862578803943272097633807118109807362400368500017774426196855707135726834690212928409528016306560593653036536030806818874327843350738179265251745519646611690648794400052276585208483997788264150433069656603162866968939865707928513458836705780348891298345456996378189574787245155830096485044089711158914240966186432568070106713029009518186140935327696433947523464332478028561185460444463111)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece619_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece619_q852_oai
