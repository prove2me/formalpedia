-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece356_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:47.249817+00:00
-- url     : https://prove2.me/submissions/400a9ee0-2b5b-4e9a-a05c-ebd29b76bf39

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
private theorem piece356_q852_oai : Chunk 11602100932 11604729320 :=
  certify 0x157276dcd3e81815c3379601c843d998337e5b922acb01bbb046a7113f2acc820749700090f76b000f406b2bed2d370db75de9726810000cfffcd412ca29f3dfff06cea12c0a54dd2ba6f4ab532c7b2680f2d65b6cf72107ca991c049807a7a99498f4fb88e0083e04b0cc16b97f9e4701a217939e34b4ee8b6992055af7a088e96cdcea592406d17c619f83a5ebaea28192539d95f7259543bc4902d659e375c1b107ec218049489dbd09b86e3a41024ef942f2618efbb1523807a0c9300857a34742c502d13c1d2f39942f988206edd1575a5ec91e934302a0093d98e325361d81f2085d9f44f7f2fe4103566af66d88d01219f818847cda0d8f7c8b99c49031993d0094f8d5587a018d232700b37e1ac57b240f06b9bfcf8798a6de81e0de51af004e3ca8fc0faba03e524f3d3f5e817525a9e9de1717a84103a51272f7ad1fdc1d81ea6b780268ae1ea18f1c0bf19b5de327888ee5228164abd39c9c788dcbac490326c202b7608aafe1f80afed03ea5872d26fdaf3c55033b27becab86061dde67c955f79776e0e6f93403cb7e18c9014264120813339c13cea287526c103bcf29b47d80c7e1f08a01e032611cdee0bee401528fd0b36b7a25a7e07451fcbab4bb243703ba945b79bd6fb41d816f7c9eafeedef36ec0ae5ea0eabdc1116e1c8e053f2ad77b0511ad8f401a96502c4479e6cee829607076247ec7fad62c6944b03d30ae1da7e37dc34e92581a7d0cae3c6392738fc0f9af7c7d1d730e9deee4802b7b12ddb08d111afc02f6bed8fdc4afa140409606aae7119a5a695b03f00d6e3750036ece0af8201fde126c5e4e74dc904025d258a78a99a36e05233e55c56abd4c5bf013b6e56c7f219d281f80bc70c89e9cbc1d3900a35a3cab1125fb048203660bce611aa57a99c302c3d618ddeff6ca87a04003a3fff21bcf370b9adef9a11c30200854158cc733acf06e58166a9c64cea060aa825c9024af121d8a40206f7ce381c5b85486bf74a3e8c10083369001d1a0c0fae181392a76ae71c86ba4b0c05bce0b0756c7fcdde80e7437039baf59b56fc0e59b761ffe917aed0e280a7afcbfc47f73103173b7a523079505b58a055c0fe16b143ec214478cf01d484e74f93df82ec8202cd0f33e14591a7d8eb3bd303da1dfe5b867561ef263d9b5a3f554d1b364b02cb9f3c194ec93a67820526fb7eaba34a62cf0405217c7f41cde26605a1c71a1c3089996f40d3f1e746d1f68c44618e042571004c7a937def40d403aaf666dcb4b8bab2680cee103ee6e2dfc220e84d02d303fb4a0fc8eb45f80bf067c133a0230aefc090ac10ea2770bec398604c6bb51d10811249dc300d4d3babf3cbe62017c11fb0467fb2f69c302001d5fff8beac76cd9b9d1e00254920659de6f14e9063dcca84b03480d74b7e5c5052a66381a7d8c495fdf0e5cf624902d6d31c3b7862c0e11c9205f46b6122c0308a5cf4700ccfe8ac2943e69e082075f40bad6602ce006cc70313676cf568f2426b24920324c1f763f0fcc2e403d37ff8bb28f5a927e2803eca92188be9bb9210c02e55f8b79a931e9ed8604ae605cd189616c3b9140800768004b7fff57fff080003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11602100932) (instOfNatNat (nat_lit 11602100932))) (@OfNat.ofNat Nat (nat_lit 11604729320) (instOfNatNat (nat_lit 11604729320))) (@OfNat.ofNat Nat (nat_lit 15666402057159673053765923338529605427279232469424476833509899070962806054921148880240915457067985633732359649389753562249698647293801690843434183803572805017202652399994970376361234467831427109645308810562889738714878448676110203410291934372613781742649845054975637330321085152347086310986595929301590897954814435626788947633835230392523522898311408525793039393073175516079447568367385317574752462638472072448239376561721680867351113996417660195793400316740523626317117016681503474983209697597113255572062056188381637589854757843922167349598802832878501216624356091860767043848345450635062706374231229999492233327980231841692418451898213726020675056122531995907036916284544799157296288795398066851742329939716598991311547700953862572675003609694855861556555613139753520840660790924471364314348562229022619756778621202054022831691629121670023252908839214514394371595903999792048672467260199312803588880396318778451652675069643321065721707897332104981899601648180014071335925032371895594010648864476999941376288785434233717715210709388559490383877910787777986947832640982452689779015994680998441694281775051053118792509894357758042531347029566970988304643923699307281771555556701450151517311953519656033362688376569044292402311717232377367038101364268437149881872740462294135333255006556027492358474232440998656866565683441283744175840743364634842529730069857945022535169076831604893322663731186519355988358552607866047810244830701049241895431016256798376990861915121103893745959786796029845460542162093722408201352592133065128724877614194030959418793936642329242588233221086778658459922079244606219365157029040729855173815798137211893963822621934169423569285167997081912734603879060817159115669103531742834019033198592418736663673001189128549727741141982446691485827649667247864779292488707295164081324028540861328003034714914952965827612048564337020694684128111428089517402381103122608952811765903083311585758158431445397897193793132004532716356772547985486702959449800603575896910100273830992082518507920131251008730970316329262606673857932774427572526076005190603319150869155643597717062769144543846537379647177189870617763371448004529466697872830402137267660257079990843698167726872651860821544884918610621716802583058237015469498612415752083621977077453833032678955862939178905821468751373617443761365984023251234991357402398899347429966253050649478229770720228525323487827114476570741892729873498595260056732318770742887803226092927744377670435743339347368682106825222526577475917159464818558505509362486699914564926679255023908417636056868545645539953669929030200450935115641434847444174591551817255989943693328438615113278668595140979209498245139811514372311229846623446756415363355656905720825907395198220966620608790246666385844985079753898617982334274109442) (instOfNatNat (nat_lit 15666402057159673053765923338529605427279232469424476833509899070962806054921148880240915457067985633732359649389753562249698647293801690843434183803572805017202652399994970376361234467831427109645308810562889738714878448676110203410291934372613781742649845054975637330321085152347086310986595929301590897954814435626788947633835230392523522898311408525793039393073175516079447568367385317574752462638472072448239376561721680867351113996417660195793400316740523626317117016681503474983209697597113255572062056188381637589854757843922167349598802832878501216624356091860767043848345450635062706374231229999492233327980231841692418451898213726020675056122531995907036916284544799157296288795398066851742329939716598991311547700953862572675003609694855861556555613139753520840660790924471364314348562229022619756778621202054022831691629121670023252908839214514394371595903999792048672467260199312803588880396318778451652675069643321065721707897332104981899601648180014071335925032371895594010648864476999941376288785434233717715210709388559490383877910787777986947832640982452689779015994680998441694281775051053118792509894357758042531347029566970988304643923699307281771555556701450151517311953519656033362688376569044292402311717232377367038101364268437149881872740462294135333255006556027492358474232440998656866565683441283744175840743364634842529730069857945022535169076831604893322663731186519355988358552607866047810244830701049241895431016256798376990861915121103893745959786796029845460542162093722408201352592133065128724877614194030959418793936642329242588233221086778658459922079244606219365157029040729855173815798137211893963822621934169423569285167997081912734603879060817159115669103531742834019033198592418736663673001189128549727741141982446691485827649667247864779292488707295164081324028540861328003034714914952965827612048564337020694684128111428089517402381103122608952811765903083311585758158431445397897193793132004532716356772547985486702959449800603575896910100273830992082518507920131251008730970316329262606673857932774427572526076005190603319150869155643597717062769144543846537379647177189870617763371448004529466697872830402137267660257079990843698167726872651860821544884918610621716802583058237015469498612415752083621977077453833032678955862939178905821468751373617443761365984023251234991357402398899347429966253050649478229770720228525323487827114476570741892729873498595260056732318770742887803226092927744377670435743339347368682106825222526577475917159464818558505509362486699914564926679255023908417636056868545645539953669929030200450935115641434847444174591551817255989943693328438615113278668595140979209498245139811514372311229846623446756415363355656905720825907395198220966620608790246666385844985079753898617982334274109442)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece356_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece356_q852_oai
