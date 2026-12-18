-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece722_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:50:28.28879+00:00
-- url     : https://prove2.me/submissions/3ba98f91-5869-48d9-b788-7fee2f4fb4be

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
private theorem piece722_q852_oai : Chunk 45333196872 45369266568 :=
  certify 0x1376ac270b24760100a2804efabbbdda78939bab1c02a987b060b76f251e80228d2dfea5dbbfe7c101a0f11a73730518f4b8a02e19023373bfa3bd9040c0fff4aaa43d0e3cca28184ce85c549b97dfa4102944791a9e240add18207b0ee42e8883ea9dbf0021d6117198b35b3ece39a0256edc774b9de659bf01af60be1d200376dd80d59a70ae78afaa59dc503a7a42de424622fdd81b71f5ba8aeb4b45cd0c0506074455b71801ab3d8001d80000800217ffff8d60a97eed79689ab1a480788b2ce26b0b49d68112c0688ae11a624193e2add96060a46ed408efe36941470051d756e1271fca1680920118eae914ccd5a6255b2405a3f38da8b3922d4d18e003e9ab20d066000a25140d44a2d4f5c718e41786006a8c6f1795e124950405aad5ba6213ff68db86076ff5c86c3437fca30407091984a3f11f10c423668026a41d352350ecafc103a41d2f1c0a639224fb9206d7c4abd639d780e40c877446facc54d0f0919601990cb6a2dffd783b03cf736a279a881ce7e8a00a6faeb9b49a6149751403ca3fb04f18a8e6a51a33d2c8075ddc11a643f5adbf1f9a42ec419c4dc55860400103ffffc00103ffff1ece96b4486f9e80edb24043b8b8ba7294045830796016bfd5c296af201996b240151f6b47d4d12893f78e0708bd51c2941ce9bc31408e5213ff50127b854e2815c32fb63faf583d4fc08622f3d1784a4a25e80e225e34de6ff01defc0fda93f1f0bd13e697e005efe83a9887869ae71403b3627aa0ac0d5097e04575f1a133369f559c300d9cce464b2d9eb134e2802b80597a23e86e2b86dbfe126cddeb151f434798e01ebcfb3e189ae2394a9356d703a2d84881c359585d7f0003effffd0003effffa1aa623067cc62100fac9008b3e17424fba8318919202296cf7dea5fd47a70408213f6802cf8dcb70fe481dc55cfbf45801153b0c034d5322630ff9335ede4819b136f45aa4e25d1b0c0eee4aa5a95706a5c8047ea7323314d4ee530c0275ba161852521383e281f73f5eaa66c14518fc0ebf543ec026ae61d608190bfea95a5d9ec4bd02d7018ffa72a348678238070e0de1479b19243d020007dffff60007dffff25bd5386f7a9d1dc09f92066f21543870c0a2e7040c396de7b64012a999319606595e7b447a55743704070b3bb06ea620745178e05419b56bf4e6fb11543003d504c39184a06e5f80b32351e9bddafb294100b7eaad66eabc6aa18206cc164941161ff5670408001f7fffc8001f7fffbcc698f3ed25ba1c55c9e681845e0bf619fdaa7be2c9000725700190842315059206c8cf9454b16ff877e47009ad06f24c6cd0469be3806ee63a588ad8d5ea7c5038b5c9235b948774358a0748846cb362684b0811408002080013800027fff680003800018000d8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 45333196872) (instOfNatNat (nat_lit 45333196872))) (@OfNat.ofNat Nat (nat_lit 45369266568) (instOfNatNat (nat_lit 45369266568))) (@OfNat.ofNat Nat (nat_lit 232416807183918930107947276902314604912103424232301952950651966673178267454166405438227833032560385236229362525341215772387265640366976420010004171904215481335659317335220779103567329674060739941609958418316696486073848607106182470843181477371525273620275701091115500247284497316336174073562365715986013779125870129589815318483927374657834879942833157619969590141131147671664989135735615606566785969276305158825822694103949904879435797884684201619757517815538528856669043883547223646172644606599023925463432849747584526616907112527830908398037604577957067032629401190418581200261775141034423328305211564579016585668922141956307143900558188950520704100681850272596866395045070540392735256716136802728731412111191529801094298223051612984000339126160359956757224712829244350313018201497725244456660748693562633829694666719210092760876229021863600595842819769456580422170478288545617087927279674350692038589779851988629056195303369383167682389146375364638969635622990037919623335619856869985482868055060899270160585476258863974809630004760341040221016500436314183287083832868965746520017328717916329046900347286858802898508595031496922014469134094694992007255768263234344137824408176399691130013587331327721106477560436899423979246489135074648698013789944127532029497174339757092383264791151231739050152429048178836298767719769679005051334975070693958388149812877679363503751807051027648284364793607108777285208404888944812747764271507487655372264995481914801580597212131427591325295737110621887430116912879151750212065220425437174225108845705060617664108710550824316446600917845462604647591371415141867204531589310372474936855804580650730630091256326201092160931618723973342588943386295649291860538640295283364052903338032019533045551813322922498146409500766220569830827805030206922384185229630516193547063240020926638026917037173276305951917851703221145310590082246758671365915779282426981021419635095053405091593289933085613311678654907879556170153244335617570641302751415892952053613316057550695456976640771231609840462921113123560257387730973635189931116362038674015107125237770048831824475013162549215039172676129547572007281015889443285312283505158491938396412534009824974050867511600005484255081136884041523719387411914023817936987251962096368994670547789735402116739226383801624883299854329690873371381642306103660992699071695623526138322680870091071107495421384581591974732511481347833960795319113729235631570681867) (instOfNatNat (nat_lit 232416807183918930107947276902314604912103424232301952950651966673178267454166405438227833032560385236229362525341215772387265640366976420010004171904215481335659317335220779103567329674060739941609958418316696486073848607106182470843181477371525273620275701091115500247284497316336174073562365715986013779125870129589815318483927374657834879942833157619969590141131147671664989135735615606566785969276305158825822694103949904879435797884684201619757517815538528856669043883547223646172644606599023925463432849747584526616907112527830908398037604577957067032629401190418581200261775141034423328305211564579016585668922141956307143900558188950520704100681850272596866395045070540392735256716136802728731412111191529801094298223051612984000339126160359956757224712829244350313018201497725244456660748693562633829694666719210092760876229021863600595842819769456580422170478288545617087927279674350692038589779851988629056195303369383167682389146375364638969635622990037919623335619856869985482868055060899270160585476258863974809630004760341040221016500436314183287083832868965746520017328717916329046900347286858802898508595031496922014469134094694992007255768263234344137824408176399691130013587331327721106477560436899423979246489135074648698013789944127532029497174339757092383264791151231739050152429048178836298767719769679005051334975070693958388149812877679363503751807051027648284364793607108777285208404888944812747764271507487655372264995481914801580597212131427591325295737110621887430116912879151750212065220425437174225108845705060617664108710550824316446600917845462604647591371415141867204531589310372474936855804580650730630091256326201092160931618723973342588943386295649291860538640295283364052903338032019533045551813322922498146409500766220569830827805030206922384185229630516193547063240020926638026917037173276305951917851703221145310590082246758671365915779282426981021419635095053405091593289933085613311678654907879556170153244335617570641302751415892952053613316057550695456976640771231609840462921113123560257387730973635189931116362038674015107125237770048831824475013162549215039172676129547572007281015889443285312283505158491938396412534009824974050867511600005484255081136884041523719387411914023817936987251962096368994670547789735402116739226383801624883299854329690873371381642306103660992699071695623526138322680870091071107495421384581591974732511481347833960795319113729235631570681867)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece722_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece722_q852_oai
