-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece847_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:54:33.402963+00:00
-- url     : https://prove2.me/submissions/884c1f02-ceb6-493c-acd8-99a65829a787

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
private theorem piece847_q852_oai : Chunk 67738056708 67865400000 :=
  certify 0xcf61706e16fcc7bb32f240c0bfc87e842fb07f39796019e7216088069776244703cc5b7f936bd368368204c41235489fff6c5c314019bca497479c757d8860087fd63777df1f9bb03162cf58481495890279204354afba3a168eb19314088df93d67b735e04000b3ffff90000e16c6672ec7c3140358c27f32210229b9f8e04000abfffffd5ce43f2bdb370cf40cad901eac92a80044264800e583df11a7c2741c31c0d76138f9902ddbb09b8e04be118ec6b978aecbf02322adc2c9940c597e1817dc5425b4021adb730c03b516118cb09eb5760810002affffdb491efc03cceac3870c02898a7fa22d2fa4398604000abffff6ed48b07d944aa342df7340195587cb6f7a95380b8e060b74b042164dd670b140f508a5f5c359c0476063ee01115c3535c4bcecb038c1d0e42af881687d8a0618878cff806c98bb5470369ebf539d00e783726381accc6f14c835c513d0200055ffffa56d4d116314eb7835d92001d564d0459ca7bd3b9240f5b3f9c34023c6bcb62810002affffabb05bacf5c8e9464daf2c0c005dbf3948b3b87a6281a42bce9ac8aaa3d7ec5004868e1b6a8650e978204000abfffeafee213ff6a4a5c43af240800167fffd2531177955a40c5c81f72207d8ad860d301f1c0c25d13d03429765f1c79600c13c6b8c644f6ce7040c4076b42a540fb57604000bbfffe7f92d2169a1d508eecab340ef18143c422bd3eb1c648100030ffff99693ea73aa244d34f0c0ed00e41d599540b4e08100032ffff900034ffff700000fffe62c0e500209a618c16c5020002e000060003e00004ad617f24c9b047b0c579a063378f4e892ac88bb5470008f0e04a2970445058a07a359b602e4ca8bef112400511a6490850901df9e4818589ecf508f6141c3b32c0800128000180013800012fe6e692e43413011f8e069e1a9dcd0101f362cc702beb99d8355b8650f78a0128c0dd6117222d982c70006bf7b739e0254fa7e38094458e2257e797040b1c023c042f89bf2af8f586005661d332919c2bdbf020005200006000560000466c6355d2eb97ad91e38048863de96c134d4f0a64d0303b83d2de5e2bca18092077f89889cdef57f163c700b3a1ba666c850adbdc92007413abff0c49a2731140c659debe27cfb25d7e00c1118662bc7d7a11c3002692fd2fc8279e64263802408827780805d8370c0140ae401c1aa8d6dd62810002d000010002d0000105a1da096c21ef9a21c90266cb1f2fa33ac1264e3806858daba5f2c71b0fc0f006a4a4a2c6726dd8600a1ccb054670ec467c301a97a4eb33461d98032d66338c231a03e7f1c023035a15488d368a3628181a00e03163ceba8f0c080016800038000d8000380003800008001380011 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 67738056708) (instOfNatNat (nat_lit 67738056708))) (@OfNat.ofNat Nat (nat_lit 67865400000) (instOfNatNat (nat_lit 67865400000))) (@OfNat.ofNat Nat (nat_lit 413670045276189883209180003449097600488198089456171324718703372703295866678937950212430669379386244054988960748075844738691521827058747776251375040919466132881867614891629555806866074837469357886021048134091026331521871811991806223157079537237693718910612123240914917402685740816097088914733390949791627618291600586094979686353027234641489316002829355403686968911317076588526776327515716844296272197141562999939315845138004132600021886579251230436436156867037654134392218128772308740545407488010555502277169705466741910205237748111229675880396098417432754552550209366978230940846746707334382906603873011882275971060084221089889624071185089157528040049208934012510332040069690844594991350237722833810557617571195563466454570291819472303265445150407669969906979632811641454689098432161593681238081083528561841882546192979850892019953407000642683680746264999604469871885736442737306043956943550198129156268888569073297969507526881683631945083021294000368384986717640099327560829049049394641274766963336687251434288016152454026506579616961725585261988992174045727676971625653029186573005744024955667520074613187340656303699741774140481292652194940182911793149855690840168396599972147370368825634439752942840779926940364479298347701221321544598590196817736888582485736503673893792591795220798051396102291136638489387752014711053840712960836892815101974948998193136022383528159876820864635299776466768545417675175567756731225406416838022369589586147451367235475173849623696241076770705714762369005086421902861804700966779386101936226958359849120959793956240224652104301585809102081801775245768169564688254409427006859760171741727755489950329141053383650747133041189120076137088816296950481036114179877005727687565289368235800764000694161998645998172084516260537803563923320460598860839452882660545180567841022788743340672795318360890533654801832454344529045561862621865618065956701625708523997636733185512138760480319561426879142916191060530545335195762851272887658938736199410475857978578899246279069142544104155411149539690333588490396696321365218347609855387678729794900819710850223543346856014535028685926064993762613980239365039155666486969281016528691805029321042947231618951726364627825341493938759904210902878295383251260627746776774625849432264722690703803300224294053780485131522099297976262446029849010869708216702304484974009604831667338647548527620644708214636561) (instOfNatNat (nat_lit 413670045276189883209180003449097600488198089456171324718703372703295866678937950212430669379386244054988960748075844738691521827058747776251375040919466132881867614891629555806866074837469357886021048134091026331521871811991806223157079537237693718910612123240914917402685740816097088914733390949791627618291600586094979686353027234641489316002829355403686968911317076588526776327515716844296272197141562999939315845138004132600021886579251230436436156867037654134392218128772308740545407488010555502277169705466741910205237748111229675880396098417432754552550209366978230940846746707334382906603873011882275971060084221089889624071185089157528040049208934012510332040069690844594991350237722833810557617571195563466454570291819472303265445150407669969906979632811641454689098432161593681238081083528561841882546192979850892019953407000642683680746264999604469871885736442737306043956943550198129156268888569073297969507526881683631945083021294000368384986717640099327560829049049394641274766963336687251434288016152454026506579616961725585261988992174045727676971625653029186573005744024955667520074613187340656303699741774140481292652194940182911793149855690840168396599972147370368825634439752942840779926940364479298347701221321544598590196817736888582485736503673893792591795220798051396102291136638489387752014711053840712960836892815101974948998193136022383528159876820864635299776466768545417675175567756731225406416838022369589586147451367235475173849623696241076770705714762369005086421902861804700966779386101936226958359849120959793956240224652104301585809102081801775245768169564688254409427006859760171741727755489950329141053383650747133041189120076137088816296950481036114179877005727687565289368235800764000694161998645998172084516260537803563923320460598860839452882660545180567841022788743340672795318360890533654801832454344529045561862621865618065956701625708523997636733185512138760480319561426879142916191060530545335195762851272887658938736199410475857978578899246279069142544104155411149539690333588490396696321365218347609855387678729794900819710850223543346856014535028685926064993762613980239365039155666486969281016528691805029321042947231618951726364627825341493938759904210902878295383251260627746776774625849432264722690703803300224294053780485131522099297976262446029849010869708216702304484974009604831667338647548527620644708214636561)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece847_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece847_q852_oai
