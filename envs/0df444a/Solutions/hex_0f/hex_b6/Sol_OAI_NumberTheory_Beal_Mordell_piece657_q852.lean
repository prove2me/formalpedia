-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece657_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:58.564522+00:00
-- url     : https://prove2.me/submissions/d532c98a-c239-41f3-8067-5b90d64d5cca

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
private theorem piece657_q852_oai : Chunk 37563832736 37587770496 :=
  certify 0x2744da35cbe4fca54a4490398b1b11c91002a87a07aba63b818062137734700ce4882584111cc67a03daf5fc8b46bf54d5ec7014867935bf65d4451218100012ffffe2bc34dc8753f6c08484900e9fb1cdf6219a18d8d92075b808fd832add98e365340d73557da59072d96d8a481bd057e83e52c8adc034de4c6b98d23ae008a4816032e69aa8c1b101dd39ec1adf317e65f810004cfffff0004cfffffa7b194971800cfb12252c00c5027f2684cd6da15b96049772b346fea6374d3124006573a3d3a23da6e0410b18d674a5a71be430261985919e6ac329b820106b97da02550ff2bf0081cf70f5047fe33a2e381212427c60dd4c423d019bdf84af32e12a4f369201cc9b54e886046f2bf00592450eff1f7d3d361801cea717f107424f4d99dfad901ca27f733a9be4971f64f9aaf0d4c4e3c8b7dcb00c9c70f6f3e96cc5e61806bb148f9c1d75cd254c903dec73b83df3d0372040013bffffb0b3984e8f14c74c554700e7adaf8f31c1f1bc16a581a5aea2ab400c0809e45023949b4877316372a82067bf01b781b219a63f030f60ff66789a34543509a077e3050f65f7b140f4003000765e55eba891a28075919c97d10204cc214902878c6b97423e998618a0186dcfa69ad30803b00ad1436d79c7c6e80a8a01de421ca2e89100f7cac4f005727e2ca201621b805d5bad3014b390fcdc5004bbff42e2732bcfc82015025799996622f4b9ea153008c931ab6d6dc61cc0013bffffb03400dd57047220ec74b0112886770483f3f87f8a0586266c796188d326c3031b7f33619c0ba151a638043b4929a7175ec2ec0a9edc23bb69f2375af6960060e2bf36a6b87534c303075d8c0bcbc0b6a040013bffffe0a823edd83364092ac3340387309655b4d971bc86017f59b46b65e825bb88cb007af5bc3391b7f711a63810b60735bfbc56892751c0c8b39f8e18f91839cc8e00718397fad605cf093140cfc66aa2b551d6bec68e063a44c2a30859b10c4300b756394372f5e551a181b6f0c1c3bfc4fb5031211ae66b73a30be8206289dfbdfb4d1df7277f34075f743cd39c972dc802d8237777c4e20207f84d030896164a807509607c6580bd2b81b59183db500a9ab41cd439f40e2a1802e5df26ba7f74c5c1b1c01e765b61d0a1a6e80c8e0166faa3e5ae2b00a8d5bf430e324eea18a0691b8cc32dd7cd8cf40365e9c444c3424b5a47de6ae06172c10b51746936f8a45aa24789f2ee7b5329a05b8b0b1f2650861bf04022f23c9da4140fb300535a6019e50098b06ef5b6f9b78c4e1dccf69d3b88a06959358512c42f034ac9ac28962178116befc10f82b67aa691c0da98c509104051a27e040013bffffc0013bffffe68dbe10acc682a63a47038d8608a901af3f59d8a05241058b5e019eb5ced240800278001c800087fffe800017ffff8000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 37563832736) (instOfNatNat (nat_lit 37563832736))) (@OfNat.ofNat Nat (nat_lit 37587770496) (instOfNatNat (nat_lit 37587770496))) (@OfNat.ofNat Nat (nat_lit 175442079917068896005393295343297372428553132002224154336003348436403431856443901651094761136491992348136757399674382644451795735209895863039966074574274157281883430232333589212044782286854468020208700414284550570984583519668765415127225111030441007554970557707013244065642433849751665335080444120255204926875851710377856725244836495435346324555694366559099431511183730863428213696369200929279022461188431827317991153270643760519048399582136712511144796070361618645245533451349001266110379392628430123375213199134677179566647759968322768658462484306796437455103885340059936754296285163001343366952030297935791248392552325754962255411052391379171836044837467106808540414219201785069290368244307903642392000255726613883808679178643648694238264164885319599624253887483431214996453560588363320175963031792972488191859960010821313061179544595664742639745621696344487885824437227842299888889092717328032145999687888626841651033287776460969729558263694973477521821628379508391025517124651922561199036644852292853980156886736233235069656374420839791730705366424819115605961329871524535406820249118105080485498856029234260597584059068381367049068541957979245736023393147992055862133798278081714865578707789536002229544339174933128952885417917324370470265584215072759170527530555041707574179533806194640299039968090512526053839303634613800139710272825075086953711042222167366608569352431297508827992299954235204530009184429904987511093628100051133242099803823352038796063221898489100928876750809042504952384956553386900723171268932597163395808218781416689171205812806704386397326858330648272752562075065490509106674965800444430504133857275865817762117944835746293172345709129911378025046567796212105600612478007660670011664654130607932905926923598074789847412705954235070775408203395888344970184496982834349589833500225193748859939127258485607537435642311733782275581995835214451577750914770380613983332797927065556197068001642754709733700312818264792437049214814634941346132944547996372094059671258121884031939194092254292573410369607513686336842401075485699915732043246682777392799435689459529459410049418960670557861230707139892279905471673794559117667609806538317196684086949221693610408608508100129193051478558891186743221933672005946101592063660106266173674531604528757170617958416041563435363727121985918832580100018643644285720197661912204734237441677229931243283184641104296895471755417308539766671743433059479524919690143410224086919111597949399969458827639508521610379273) (instOfNatNat (nat_lit 175442079917068896005393295343297372428553132002224154336003348436403431856443901651094761136491992348136757399674382644451795735209895863039966074574274157281883430232333589212044782286854468020208700414284550570984583519668765415127225111030441007554970557707013244065642433849751665335080444120255204926875851710377856725244836495435346324555694366559099431511183730863428213696369200929279022461188431827317991153270643760519048399582136712511144796070361618645245533451349001266110379392628430123375213199134677179566647759968322768658462484306796437455103885340059936754296285163001343366952030297935791248392552325754962255411052391379171836044837467106808540414219201785069290368244307903642392000255726613883808679178643648694238264164885319599624253887483431214996453560588363320175963031792972488191859960010821313061179544595664742639745621696344487885824437227842299888889092717328032145999687888626841651033287776460969729558263694973477521821628379508391025517124651922561199036644852292853980156886736233235069656374420839791730705366424819115605961329871524535406820249118105080485498856029234260597584059068381367049068541957979245736023393147992055862133798278081714865578707789536002229544339174933128952885417917324370470265584215072759170527530555041707574179533806194640299039968090512526053839303634613800139710272825075086953711042222167366608569352431297508827992299954235204530009184429904987511093628100051133242099803823352038796063221898489100928876750809042504952384956553386900723171268932597163395808218781416689171205812806704386397326858330648272752562075065490509106674965800444430504133857275865817762117944835746293172345709129911378025046567796212105600612478007660670011664654130607932905926923598074789847412705954235070775408203395888344970184496982834349589833500225193748859939127258485607537435642311733782275581995835214451577750914770380613983332797927065556197068001642754709733700312818264792437049214814634941346132944547996372094059671258121884031939194092254292573410369607513686336842401075485699915732043246682777392799435689459529459410049418960670557861230707139892279905471673794559117667609806538317196684086949221693610408608508100129193051478558891186743221933672005946101592063660106266173674531604528757170617958416041563435363727121985918832580100018643644285720197661912204734237441677229931243283184641104296895471755417308539766671743433059479524919690143410224086919111597949399969458827639508521610379273)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece657_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece657_q852_oai
