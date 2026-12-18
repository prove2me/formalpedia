-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece178_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:53.382966+00:00
-- url     : https://prove2.me/submissions/3188917d-9303-404c-b6fd-f6b1109917b3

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
private theorem piece178_q852_oai : Chunk 3818856448 3819150760 :=
  certify 0x30000cffffef38d7161396a7d4835c9014db74121d8a0bda7e1a5801b59ae30c99f7e9b4c501dfc1b71edc3d81d5a8a03e013db24bdbca3f44bf34062de976efca788c7dca4818536133947b797f873c901d2f4dba37d584b7f36a5807576b14ecbd5d82cfc08fcddbafbfd230825ba481066d198242832c2dec7cd01532db1ccdb72d6bf68a03c2ee90ee7cc75c01c0cb02424d6c75b2bf36d6aa9207106db5a379d09dd38c701eb1b2ad7521180528206261297747d4faff93c7022cd808f958c7525af5a58154cdca56cca2331fa9c9027e8f75aa7d54b3007292037e35e5627ca3b7c4c5240d9c8e7595a2eead95a8e0539f2c1b6dd5b65c6f470287a86c1bcee63fc768a03537207c6a887a41a0324081067315f8d5cca3fe8e0597307eddee388ba9d14066860a7f87c8beb67e0445ff45f2e1e52e15652409f0982c5194771058e8e06d1d6aaee996639eb4303978aca37105c83912180e5e62ebbf40bf26a051c037763057e741bf978a2809648cb53d920920550c0ab64ff61da8a3ee036281508a434ddd644b8750c04c2f0b7432c15320ca280cd223628faf039fabc502af67833f2ac29a6d8203c7904e31a4bfb16c51406ef21782f990408d78603b79380f1a141677d514076dcdbb873c06afa46280fc23920dc65d68dcd0c0714460147f08c285786062949569e057886f5040760e8fbc620b151be080c431997307673724fc0ac1a43df5e079880d20d952b20d12afcfc07dba28ed3f140520876960336b3bdaad8780df682d340a5d40d7fb69926b9c769601d4f507088a1ffe73f01364d70177e56bb20ebf9a03a66f3b351c16d66e26b4f03274084030723dbc3699204e0f2bd7a24dcf29f04069f5f5b7f5caa0ef9fce68044cf3d060cbdd853d01be03474a6cd3d4c41f29a03fb0a3bfe14bc4a8d04036d9868ceece8b54fb6480e6a543174ebb634989d4d022bf9f131b9e774071a258077cf2aad229727eec03287a87c7c93640ef7a480f8fbb835dfb37126e74901f1f29a31be1d06720657064e96fa9b11e9ff240c80409d98fccedb760242014c798665362f514064e627a1aa3f2f0a7e073fe9129d0f3c9158cc7030836d4e13764e9d7a014dce3520f828e339747024e1be7b1b70b6ca32592023734a2b4e3c671e1247038267bb9cdf2643210a380ee89ecb9565158fd671c09d037f170bb92951e8073f8f68725fa0121151c0f13902197940439c819127edc549d13fbf4c5024356acd810a7e69d81f61289315d0a2c69b45021a015cfaa2be289d8008763fa8e722e45b3450196d758745e2def5c98a055c2d77d0e9eb38bb0157843a1e63b4197c5a3804841c618159d731bf0c070430cbcbb3f6fd58e8e044c44e3a58eafcd40144458a966d0e87678601b13c910243f62cef2ca565702fa78827e0fee2c71f466570e938005b3abb1404de5ac6d97e271b79126f01b6046cd7b293466efcbafa4c411f2dd4319042a180c890a61f7229090844500e0064e0fb1bfcd42a180e0c01f25523e06e5c26df15888e1530375651dc303253b9fb92bb54d564a92042cd2e83af27d7dcf40493fcf59fa88600ea080927f9eb3f510c01d4100ab3db297bcf87412cedeeaa03eb6d01ddeafcd36f4a23280fc93efad77ac65804765573d0f3dc2e04100ec43ab3ad1dfec65da833aa05d2a2cbbf66ab3b801808004f8000980006800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3818856448) (instOfNatNat (nat_lit 3818856448))) (@OfNat.ofNat Nat (nat_lit 3819150760) (instOfNatNat (nat_lit 3819150760))) (@OfNat.ofNat Nat (nat_lit 2440959013159884142843636860110466456963475103952265670873093867032635225716218844163947166673930175322864398404111765040748665785134953670431253641470790412678850865920128594399205390850763774829162404256625831208611399416449447221141542969764723336832963137717840707387989499298099549828439534114078588236554643821105650163534799356147567103899014563746477091898009702134350038865706831045262282503252950229718800807452985550980022985535783569657637564726894628559302087278860565453020354821861756761101076406164120190955835401687021733030095004626511270830914099556653970095308273972123782108940593406898852062000226861505832017821104613425908052583266874805800238476898495146502655393526169124757163865313644663241396442308172651112611723282763426127661142446999161903155623570520211743422006356376516385748274242513486104686794888210631416248689804243368788688650322851406442494461765445914676501049646945581434487376364272787748218665988943061867140205985381945353419154089648368973289212375717341629416199809535660746433796048122960270233344721242920574121320562557601841967665026679276070660024268895883047621562777106162591127765586068419820558998498005864352521367068254876044783259589817619309806255038056141831663061329301294255307287960438397305470891358083484850553499041675604378631190521707491338090414038101746634890999535737556291080136859330714819156099556064834516285350238508253243571308580581739406784736023723248838580932741003986813383255420085564726360158483391457633703220680312536808601932732909127185017473136878154406032066347299966119577402049758295161553674002887161443868817619756499534535581080350045865828623110877116011190530873566429667792450165514629070635219564019751874245862369234010683969257378211722966333891680850852117747203728707002107710229894364490971872797243007779558583118727051477507129050526381084134114360955651721631344136691862439692056467132004481881607700740241533913765892074874035905830966200318242377171147629655029580173747924752390777835655477467350367392697155013419781751133308976330129826228355706140525817046728890943968709549167382202194595255981762871248000266716372298508709557317198572163953632066706469354743393587899323210664837685557058448102822700556722196098613169041667064597706670393860595788544113459721299594200286645378158932762551768245603328840813307293200459239652854251182163203936023772908517634943172429615688641259792978666046901107827761431013997029104122043303405425834858283156087402152961641511151737247217301268532611705728765224420835724952456716147357140026209253998146024512625343608005121152280084840994246602723772843062732550045348442052135158044516704829661566915254866348532258251526662779596348279531869201829853824753080447760749286569647643527176495673457179059248816787611666043977580400688200707983475066859478979267187744745478308775748748583932665087743598738551952789375401368300208610605648153221788656558282467633010810411708017653499194765737984) (instOfNatNat (nat_lit 2440959013159884142843636860110466456963475103952265670873093867032635225716218844163947166673930175322864398404111765040748665785134953670431253641470790412678850865920128594399205390850763774829162404256625831208611399416449447221141542969764723336832963137717840707387989499298099549828439534114078588236554643821105650163534799356147567103899014563746477091898009702134350038865706831045262282503252950229718800807452985550980022985535783569657637564726894628559302087278860565453020354821861756761101076406164120190955835401687021733030095004626511270830914099556653970095308273972123782108940593406898852062000226861505832017821104613425908052583266874805800238476898495146502655393526169124757163865313644663241396442308172651112611723282763426127661142446999161903155623570520211743422006356376516385748274242513486104686794888210631416248689804243368788688650322851406442494461765445914676501049646945581434487376364272787748218665988943061867140205985381945353419154089648368973289212375717341629416199809535660746433796048122960270233344721242920574121320562557601841967665026679276070660024268895883047621562777106162591127765586068419820558998498005864352521367068254876044783259589817619309806255038056141831663061329301294255307287960438397305470891358083484850553499041675604378631190521707491338090414038101746634890999535737556291080136859330714819156099556064834516285350238508253243571308580581739406784736023723248838580932741003986813383255420085564726360158483391457633703220680312536808601932732909127185017473136878154406032066347299966119577402049758295161553674002887161443868817619756499534535581080350045865828623110877116011190530873566429667792450165514629070635219564019751874245862369234010683969257378211722966333891680850852117747203728707002107710229894364490971872797243007779558583118727051477507129050526381084134114360955651721631344136691862439692056467132004481881607700740241533913765892074874035905830966200318242377171147629655029580173747924752390777835655477467350367392697155013419781751133308976330129826228355706140525817046728890943968709549167382202194595255981762871248000266716372298508709557317198572163953632066706469354743393587899323210664837685557058448102822700556722196098613169041667064597706670393860595788544113459721299594200286645378158932762551768245603328840813307293200459239652854251182163203936023772908517634943172429615688641259792978666046901107827761431013997029104122043303405425834858283156087402152961641511151737247217301268532611705728765224420835724952456716147357140026209253998146024512625343608005121152280084840994246602723772843062732550045348442052135158044516704829661566915254866348532258251526662779596348279531869201829853824753080447760749286569647643527176495673457179059248816787611666043977580400688200707983475066859478979267187744745478308775748748583932665087743598738551952789375401368300208610605648153221788656558282467633010810411708017653499194765737984)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece178_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece178_q852_oai
