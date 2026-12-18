-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece284_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:47.993727+00:00
-- url     : https://prove2.me/submissions/6faeb63c-85c8-41b5-962f-093f18b64b37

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
private theorem piece284_q852_oai : Chunk 7710469344 7711645788 :=
  certify 0x44abc568d30a19bc382b9a01dc253a6859e8b8ab0400f6ae8d9942deda819264a35fd5cc0a2fcbb2fd1638b8f8c3aacdfbf2251110d5c3777127f3f5cf015fc34a33f28576c4ae19fa9933c618bd02d6e4649ff9e89ec3f036f0edfca4f3b15d78afc1da45e23b58ae67fb91ca058ee6f7296b812f6cf4d4a22d352ebf724319034d1fe0265e0e680623ad1fb5eb619e570c0b5e25ba0b14605cc691068c78cf8fc28857805945e1a52c38626c5749ab015959a067b8bf190217aedb72ace0a7e97baa6823067801128c04e16188609c102d125140c4344bee52cdcfaba6a2356b86dd8701ee35ebbc7be854902f7894e688061a37d7a93d6bb7acccc3e3d5b95eb9de281bb09201440be2b6df9f94d5f710058b6986a347b9b85d4b5a227c142a8a92974c0ed501da4b2a18cd3577386ec0a74479fb6cddb1c0c952e2e8c7b1450bc78f3a7443d51652e0dd6c3c076e95b65948e94fc48d4a96481708822f3fa16b0dc1c8f6a61fa092cdd800e47b530fd04966ec0d34728d9a15dc3a2618e04f6bc58aa857da32f40b99c715c63a9e00472a801af93f9becaa3411058daa9c1b1461137891b247f3415be780d877ca5821eacf4e89619db8b51304c3e381139cddcae4a2c60bd01018180c0c0601938865dd43729db66c700a366f9e521b247dd80a468aa2eadfb60d1c102e1114a377500044c23b9893ca525620783b2cc1654735db54df78fe3c8a63e880abea26cb15bfb0e44d49c7ac56c7cecb82065d4dc4940db1e9ae4965d242ac72500a82eabee7336d4baee05758a4a49e0ceccd02838b2d25302b61c62764a9fc881eccf873240acc4faacfed04dd25c4aeea1d4a66cdc283e2a3de24d8b36eadda8cc3081de681af5be34f3ed46cb8187d6fe46ad871172f8e0022239b24026f67af40b4bcd4fbebc3e315578e047d3e276b45971e6f40b494906972a6e090fd52da44280451a2c3f274b02cba1614763fb12a5a06eed0a6981cf34ad175206acb8f4d0aee5a37ec565498e06f710386687d7dcef40338aa73b20db5b94298e0480959689f3b76d40f04ef023664f70c5f0fb33a7a956c2dd062af0dfd680658079a1d864915ace0e81933e2c2dcb104a79201993a0bb5d5a1e6e40c7ec1ef2b61af89ad8605845bfe497d273e54cb4bd21d61ac586e31fcd083d7d095f9b4c4d2d95695fd10d1037ac46a76906f59701cf9b8004b1a48213b1c0c4808f3ad1ad1f457cd550a1890f11ef8b70e33a938e4f10292cb1c9248f16981ccd1950534cc2cb98000a7fff3800b87fff1801f5cc5c9b03bb879de681955438bd481328899ad2c0cac1084af55e904c1d8960473c6cd68ee572bde4e3340a1a885e503c26a2f1639604e541e5b8db1cb2e4f14005332ca97d15dad927e4809fac7f79e52c257f9bb2c08eb65996266bd989a4e9600e0788458c50a3f091524011746cffb369ad6f156481f722bf773adaa680e31c07404a6ec56e7f39241296044ac95fa1960ba82fe0cb024b9258c36d22040c7e381d588285827c94665f11c0675cff3c25393e8fade481161a19b435a9fa93f3f2c0913f532da64a78c300d9601b697a84f53490820cf240ad668c373f90bd28a22480e28df9c3aebd2a4b65c903038b19abf7267d64a69206b1ed5e7120823c86f140a3d7beabdf5a11bef66481c210210ae0f39329d0c0ab586b991ea34f6781a4804fd22a74940b2cc4cc501f65e1d6e6f03518ff8a01bffd92d65453340c0c700f9b63c8a1da48f7e463811ff9a8121b2fb93b08c903143138f27b794fcb5e380ed7d2addb28336e8051c0375ec385bcd3185d96280f9a572813e97c521bc502de516d1fc1e7109c98a057109c8f0b93f815a7140653a55c55cefa79c0e2813381aaf1140b85b8ff1c0fc1bbebdc3d5d1ce486063043ea1fee2046cf5140d4b1c9506a4c4581d628043fab594bff443d790c0b0521371f4f593e62a28190ac59c7c84ad0138759c7bcf22b7002180d9931d5e791766eb70c0b9b2bcd7880d47dc81f789ff978134b64cfc0cd5342f6c117a94e98607f2117f85d3af36210408ae157766d5b08fee8605bea60af25e32ff0b04036507c1ec2b4a99e608107b5b18ccbee97c490c0c8011abaa53d63d5e0819781e627aaceb507c1035d7e3f28ebaf15bdf818d4d1e508114dfe5993cd02d8c22cf65a33ecf5f800ca465d2f7d379e9cf49030e073b6c5250c525f81a223d0c8584e011efc0703fa1cef825e2dc8131d8fa1d5136ab8efc0c28d8c2a218bb884427960619b71932054f9c8f40800b8800467fff97fff580002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7710469344) (instOfNatNat (nat_lit 7710469344))) (@OfNat.ofNat Nat (nat_lit 7711645788) (instOfNatNat (nat_lit 7711645788))) (@OfNat.ofNat Nat (nat_lit 10579765718700557991794446705518441188400023032582273151779066569302706434476710230866300655930881598338520555709086632911513200466326840998365862735669641107054542001395691907468025258403109210066653090102786854333287567611496905812394185330604999590400361196391301914580686310536882310419762939826539288773870057288104108880001130564891473322511258083472833563160315840011440223027403542997313784171610343402205747760268263886388921225477340898516147235564209266611873115462590634824731183919145774490323337594194370490148968742602662791310380525019059801954207682722196936570473987340824260300664734972027577202568317892310480222067071914863528277617822403216678347062347578921801725513544322484319977966801468055406236571871231378968938564373297161406998520363770498396831902513774841349289025839812513932760128004205654197920860680616559817015127028422325899635200043467070128333922026202932221262189959268745706906449823629627810097354760609548340676892586574590493407317073493902996406986136126919109867074121605745586593294854622313667386355814824497505466353860265898601176925065365018527154758118967898468728360404561517753120691495144704881272586845894371468113851331874807155100904483911436936019573764923042299659425233727421299585257127066006753582333613933306705647370905736482675262185494501829435923933700138506053686883263833494508517099236167597885858544661330752033343038992124596406306674502953388893964996933786646555775759883639149402202313058878319742146309555546574378144130955844462394079472115821282745674702694989347197273527599315326538270377483601688788985360046932668471598773064883421527430006785592087022031572709444563483467917981354076834904568817205255046554260950272679805649886903331596584752152659292883117932467400558290189907089901476466197140208771307403031337893573913903322786881317641041619655952623484545384440934709580008071248151995329093698871626252691428760480652860455741284249948881221167918308589175243007547427185254735701541826988406366649026168601740975828590741071859680337092665891763330446945701781677791408018406633783519988674180454131028550279501735273714814658738322505989360078063391988629971730109902736792397380392431407387081423092768502844725064060025338564628185802407720067783474106705203506314252891489378930086151492075550771996513179628864856252933587987783593813464943000161281487549362186242608328041241849374989291811716956860652786814444569885545136623673397656974177518398655495534327124842024564963699117454428933922605475485871673343148727357761315279123095988140690028959855302845078875732196501080993872198912772016621667163359695892142252276005502398469134446688337496927114177726124114332086051308313019965968772706332557407585214128641970378487184189988758443212496099329403116553896258354603635717626018949034166960004644314461261914431087537074209653618650698305300213132450535502734910391371948883284423767513598064605422213481525184194375805539279531881373147549113536500064591851070755318436714936060159657867155426333612613924839180103450656309543283856323580688297726225238117099168379594232596832644418793833387668812653718830026914252862166315413204785658112742076835400065207732078445924807836229481260895800358330533987670634019981328890695671739815908796016392876157131508512885446030162015094859311925106539402095327495464079266261910835545229946639949647237344635718706953133560960590541373483025772971539137167036201465470637046803873076545699723298778110680279236981308793561873427719052827788103530637465403815432519853941421280539888528025161392094344886991689918525804286895676460078375423385168580012848755257748589145360638410460322194151219426752793818271546611118163217412059200015537397162692089978752016966503567084852798809912250888677110619505854886239066705937287736496762812460956416969544773046320073245880262798196168023509968857250980628535964602069745696228135301835246028896772514734269583437396071017876766078974412575659838187339841791457879214656061441) (instOfNatNat (nat_lit 10579765718700557991794446705518441188400023032582273151779066569302706434476710230866300655930881598338520555709086632911513200466326840998365862735669641107054542001395691907468025258403109210066653090102786854333287567611496905812394185330604999590400361196391301914580686310536882310419762939826539288773870057288104108880001130564891473322511258083472833563160315840011440223027403542997313784171610343402205747760268263886388921225477340898516147235564209266611873115462590634824731183919145774490323337594194370490148968742602662791310380525019059801954207682722196936570473987340824260300664734972027577202568317892310480222067071914863528277617822403216678347062347578921801725513544322484319977966801468055406236571871231378968938564373297161406998520363770498396831902513774841349289025839812513932760128004205654197920860680616559817015127028422325899635200043467070128333922026202932221262189959268745706906449823629627810097354760609548340676892586574590493407317073493902996406986136126919109867074121605745586593294854622313667386355814824497505466353860265898601176925065365018527154758118967898468728360404561517753120691495144704881272586845894371468113851331874807155100904483911436936019573764923042299659425233727421299585257127066006753582333613933306705647370905736482675262185494501829435923933700138506053686883263833494508517099236167597885858544661330752033343038992124596406306674502953388893964996933786646555775759883639149402202313058878319742146309555546574378144130955844462394079472115821282745674702694989347197273527599315326538270377483601688788985360046932668471598773064883421527430006785592087022031572709444563483467917981354076834904568817205255046554260950272679805649886903331596584752152659292883117932467400558290189907089901476466197140208771307403031337893573913903322786881317641041619655952623484545384440934709580008071248151995329093698871626252691428760480652860455741284249948881221167918308589175243007547427185254735701541826988406366649026168601740975828590741071859680337092665891763330446945701781677791408018406633783519988674180454131028550279501735273714814658738322505989360078063391988629971730109902736792397380392431407387081423092768502844725064060025338564628185802407720067783474106705203506314252891489378930086151492075550771996513179628864856252933587987783593813464943000161281487549362186242608328041241849374989291811716956860652786814444569885545136623673397656974177518398655495534327124842024564963699117454428933922605475485871673343148727357761315279123095988140690028959855302845078875732196501080993872198912772016621667163359695892142252276005502398469134446688337496927114177726124114332086051308313019965968772706332557407585214128641970378487184189988758443212496099329403116553896258354603635717626018949034166960004644314461261914431087537074209653618650698305300213132450535502734910391371948883284423767513598064605422213481525184194375805539279531881373147549113536500064591851070755318436714936060159657867155426333612613924839180103450656309543283856323580688297726225238117099168379594232596832644418793833387668812653718830026914252862166315413204785658112742076835400065207732078445924807836229481260895800358330533987670634019981328890695671739815908796016392876157131508512885446030162015094859311925106539402095327495464079266261910835545229946639949647237344635718706953133560960590541373483025772971539137167036201465470637046803873076545699723298778110680279236981308793561873427719052827788103530637465403815432519853941421280539888528025161392094344886991689918525804286895676460078375423385168580012848755257748589145360638410460322194151219426752793818271546611118163217412059200015537397162692089978752016966503567084852798809912250888677110619505854886239066705937287736496762812460956416969544773046320073245880262798196168023509968857250980628535964602069745696228135301835246028896772514734269583437396071017876766078974412575659838187339841791457879214656061441)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece284_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece284_q852_oai
