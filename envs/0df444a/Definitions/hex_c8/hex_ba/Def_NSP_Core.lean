-- Prove2me | Definitions.hex_c8.hex_ba.Def_NSP_Core
-- name    : NSP_Core
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:57:55.589471+00:00
-- url     : https://prove2.me/theorems/c8baf5cc-b243-47c5-b75e-1d4164df3b7f
-- title:
--   Bundle method with Gaussian centers: abstract algorithm (support library)
-- statement:
--   Support library for the formalization of the nondual Lipschitz convex optimization algorithm of Martínez-Rubio and Guzmán. It defines the abstract bundle method with mixed-norm Gaussian centers in normalized units: the $\ell_e$ norms $\|x\|_e=(\sum_i |x_i|^e)^{1/e}$, cutting-plane models, the multiplicative-weights certificate for the level problem, the penalized subgradient solver with Slater repair for the lifted sample problem (13), Monte Carlo centers, the macro step of Algorithm 1 and its parameters, together with the analysis vocabulary (exact lifted optimizers, exact and numerical Gaussian centers, the good event of the randomized analysis).
-- source:
--   Martinez-Rubio, Guzman: Stable Movement for Nondual Lipschitz Convex Optimization (mission resource); formalization support library

import Definitions.hex_d6.hex_ab.Def_NondualStable_Optimization_Sampling

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI

variable {d : ℕ}

noncomputable def dotV (x y : Vec d) : ℝ := ∑ i, x i * y i

noncomputable def sgnR (x : ℝ) : ℝ := if x < 0 then -1 else if 0 < x then 1 else 0

noncomputable def powSum (e : ℝ) (x : Vec d) : ℝ := ∑ i, |x i| ^ e

noncomputable def nrm (e : ℝ) (x : Vec d) : ℝ := powSum e x ^ (1 / e)

noncomputable def supAbs (x : Vec d) : ℝ := ⨆ i, |x i|

noncomputable def gradNorm (e : ℝ) (x : Vec d) : Vec d :=
  fun i => sgnR (x i) * |x i| ^ (e - 1) / nrm e x ^ (e - 1)

noncomputable def gradHalfSq (e : ℝ) (x : Vec d) : Vec d :=
  fun i => nrm e x ^ (2 - e) * (sgnR (x i) * |x i| ^ (e - 1))

def vget (x : Vec d) (i : ℕ) : ℝ := if h : i < d then x ⟨i, h⟩ else 0

noncomputable def cutVal (C : ℕ → Vec d × ℝ) (i : ℕ) (x : Vec d) : ℝ := (C i).2 + dotV (C i).1 x

noncomputable def model (n : ℕ) (C : ℕ → Vec d × ℝ) (x : Vec d) : ℝ :=
  (List.range n).foldl (fun m i => max m (cutVal C i x)) (cutVal C 0 x)

def bodyK (a : ℝ) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) : Set (Vec d) :=
  {x | x ∈ ball (ENNReal.ofReal a) 1 ∧ ∀ i < n, cutVal C i x ≤ h}

noncomputable def argmaxAbs (c : Vec d) : ℕ :=
  ((List.range d).foldl
    (fun (p : ℕ × ℝ) i => if p.2 < |vget c i| then (i, |vget c i|) else p) (0, -1)).1

noncomputable def lmo (a1 : Bool) (ex : ℝ) (c : Vec d) : Vec d :=
  if a1 then
    fun i => if i.val = argmaxAbs c then (if c i < 0 then 1 else -1) else 0
  else
    fun i => -(sgnR (c i)) * |c i| ^ ex / nrm (ex + 1) c ^ ex

structure MWState (d : ℕ) where
  w : ℕ → ℝ
  xs : Vec d
  dbest : ℝ

noncomputable def mwRound (n : ℕ) (C : ℕ → Vec d × ℝ) (a1 : Bool) (ex U η : ℝ)
    (s : MWState d) : MWState d :=
  let W := ∑ i ∈ Finset.range n, s.w i
  let lam : ℕ → ℝ := fun i => s.w i / W
  let c : Vec d := fun k => ∑ i ∈ Finset.range n, lam i * (C i).1 k
  let x := lmo a1 ex c
  let dval := ∑ i ∈ Finset.range n, lam i * (C i).2 + dotV c x
  { w := fun i => s.w i * (1 + η * ((cutVal C i x - U) / 4))
    xs := s.xs + x
    dbest := max s.dbest dval }

noncomputable def cert (n : ℕ) (C : ℕ → Vec d × ℝ) (a1 : Bool) (ex U ell η : ℝ) (K : ℕ) :
    ℝ × ℝ × Vec d :=
  let s := (mwRound n C a1 ex U η)^[K] ⟨fun _ => 1, 0, ell⟩
  let y : Vec d := (1 / (K : ℝ)) • s.xs
  (s.dbest, model n C y, y)

structure SP where
  a : ℝ
  b : ℝ
  s : ℝ
  R1 : ℝ
  Rb : ℝ
  mu : ℝ
  eta : ℝ
  rho : ℝ
  M : ℝ
  step : ℝ
  K : ℕ
  sig : ℝ
  thr : ℝ

noncomputable def posP (x : ℝ) : ℝ := max x 0

noncomputable def Fobj (P : SP) (g u v : Vec d) : ℝ :=
  nrm P.b v ^ 2 / 2 + P.mu / 2 * nrm P.s u ^ 2 - P.eta * dotV g u

noncomputable def pen (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) (u v : Vec d) : ℝ :=
  posP (nrm 1 u - P.R1) + posP (nrm P.b v - P.Rb) + posP (nrm P.a (u + v) - 1) +
    ∑ i ∈ Finset.range n, posP (cutVal C i (u + v) - h)

noncomputable def viol (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) (u v : Vec d) : ℝ :=
  (List.range n).foldl (fun m i => max m (cutVal C i (u + v) - h))
    (max (max (max 0 (nrm 1 u - P.R1)) (nrm P.b v - P.Rb)) (nrm P.a (u + v) - 1))

noncomputable def Phi (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) (g u v : Vec d) : ℝ :=
  Fobj P g u v + P.M * pen P n C h u v

noncomputable def ind (b : Prop) [Decidable b] : ℝ := if b then 1 else 0

noncomputable def subgrad (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) (g u v : Vec d) :
    Vec d × Vec d :=
  let x := u + v
  let ga : Vec d := gradNorm P.a x
  let gc : Vec d := fun k => ∑ i ∈ Finset.range n,
    ind (0 < cutVal C i x - h) * (C i).1 k
  let gu : Vec d := fun k => P.mu * gradHalfSq P.s u k - P.eta * g k +
    P.M * (ind (0 < nrm 1 u - P.R1) * sgnR (u k) + ind (0 < nrm P.a x - 1) * ga k + gc k)
  let gv : Vec d := fun k => gradHalfSq P.b v k +
    P.M * (ind (0 < nrm P.b v - P.Rb) * gradNorm P.b v k + ind (0 < nrm P.a x - 1) * ga k + gc k)
  (gu, gv)

noncomputable def projB (ρ : ℝ) (u v : Vec d) : Vec d × Vec d :=
  let r2 := dotV u u + dotV v v
  if ρ ^ 2 < r2 then ((ρ / Real.sqrt r2) • u, (ρ / Real.sqrt r2) • v) else (u, v)

structure SGState (d : ℕ) where
  u : Vec d
  v : Vec d
  bu : Vec d
  bv : Vec d
  bval : ℝ

noncomputable def sgStep (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) (g : Vec d)
    (s : SGState d) : SGState d :=
  let φ := Phi P n C h g s.u s.v
  let better := decide (φ < s.bval)
  let ξ := subgrad P n C h g s.u s.v
  let w' := projB P.rho (s.u - P.step • ξ.1) (s.v - P.step • ξ.2)
  { u := w'.1, v := w'.2,
    bu := if better then s.u else s.bu,
    bv := if better then s.v else s.bv,
    bval := if better then φ else s.bval }

noncomputable def slaterLift (P : SP) (Γ : ℝ) (y : Vec d) : Vec d × Vec d :=
  let u : Vec d := fun i => if P.thr < |y i| then y i else 0
  ((1 - Γ / 64) • u, (1 - Γ / 64) • (y - u))

noncomputable def solveSample (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d) :
    Vec d :=
  let w0 := slaterLift P Γ y
  let s0 : SGState d := ⟨w0.1, w0.2, w0.1, w0.2, Phi P n C h g w0.1 w0.2⟩
  let s := (sgStep P n C h g)^[P.K] s0
  let V := viol P n C h s.bu s.bv
  let th := V / (V + P.sig)
  ((1 - th) • s.bu + th • w0.1) + ((1 - th) • s.bv + th • w0.2)

noncomputable def centerA (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y : Vec d)
    (Ns : ℕ) (θ : ℝ) (blk : ℕ → Vec d) : Option (Vec d) :=
  if ∃ j < Ns, θ < supAbs (blk j) then none
  else some ((1 / (Ns : ℝ)) • ∑ j ∈ Finset.range Ns, solveSample P n C h Γ y (blk j))

structure AP where
  sp : SP
  a1 : Bool
  exA : ℝ
  T : ℕ
  eps : ℝ
  K1 : ℕ
  etaMW : ℝ
  Ns : ℕ
  theta : ℝ
  maxit : ℕ
  G : ℝ
  R : ℝ

structure AState (d : ℕ) where
  n : ℕ
  C : ℕ → Vec d × ℝ
  lower : ℝ
  upper : ℝ
  best : Vec d
  inPh : Bool
  l0 : ℝ
  gap : ℝ
  done : Bool
  hist : History d

noncomputable def clampA (a : ℝ) (z : Vec d) : Vec d := if nrm a z ≤ 1 then z else (1 / nrm a z) • z

def blockOf (Ns t : ℕ) (ω : Tape) : ℕ → Vec d := fun j => sampleGaussian d Ns t j ω

def startPhase (s : AState d) : AState d :=
  if s.inPh then s else {s with inPh := true, l0 := s.lower, gap := s.upper - s.lower}

noncomputable def astep (P : AP) (O : Oracle d) (ω : Tape) (s : AState d) : AState d :=
  if s.done then s else
  if s.inPh = false ∧ s.upper - s.lower ≤ P.eps then {s with done := true} else
  let s1 := startPhase s
  let cr := cert s1.n s1.C P.a1 P.exA s1.upper s1.lower P.etaMW P.K1
  if s1.l0 + s1.gap / 8 ≤ cr.1 then {s1 with lower := max s1.lower cr.1, inPh := false} else
  if P.T ≤ s1.n then {s1 with done := true} else
  match centerA P.sp s1.n s1.C (s1.l0 + s1.gap / 4) s1.gap cr.2.2 P.Ns P.theta
      (blockOf P.Ns (s1.n - 1) ω) with
  | none => {s1 with done := true}
  | some z0 =>
    let z := clampA P.sp.a z0
    let ans := O s1.hist (P.R • z)
    let fz := ans.val / (P.G * P.R)
    let gz : Vec d := (1 / P.G) • ans.grad
    {s1 with n := s1.n + 1,
             C := Function.update s1.C s1.n (gz, fz - dotV gz z),
             hist := s1.hist ++ [⟨P.R • z, ans⟩],
             upper := if fz < s1.upper then fz else s1.upper,
             best := if fz < s1.upper then z else s1.best,
             inPh := decide (s1.l0 + 3 * s1.gap / 4 < fz)}

noncomputable def aInit (P : AP) (O : Oracle d) : AState d :=
  let ans := O [] 0
  let f0 := ans.val / (P.G * P.R)
  let g0 : Vec d := (1 / P.G) • ans.grad
  { n := 1, C := Function.update (fun _ => (0, 0)) 0 (g0, f0), lower := f0 - 1, upper := f0,
    best := 0, inPh := false, l0 := 0, gap := 0, done := false, hist := [⟨0, ans⟩] }

noncomputable def aRun (P : AP) (O : Oracle d) (ω : Tape) (k : ℕ) : AState d :=
  (astep P O ω)^[k] (aInit P O)

structure Consts where
  pr : ℝ
  qr : ℝ
  q2 : Bool
  D0 : ℕ
  cE : ℝ
  kSG : ℕ

structure NatPrm where
  L : ℕ
  D : ℕ
  na : ℕ
  nb : ℕ
  LD : ℕ
  LT : ℕ
  Ns : ℕ
  K1 : ℕ
  BIG : ℕ
  K2 : ℕ
  maxit : ℕ

noncomputable def mkNat (c : Consts) (d T : ℕ) (δ : ℝ) : NatPrm :=
  let L := ⌈Real.log (2 * (d : ℝ) + 2)⌉₊
  let D := c.D0 * T * L
  let na := ⌊c.pr * D⌋₊
  let nb := if c.q2 then 2 * D else ⌊c.qr * D⌋₊
  let LD := ⌈Real.log (1 / δ)⌉₊
  let LT := ⌈Real.log (2 * (T : ℝ))⌉₊
  let Ns := 2 ^ 20 * d * T ^ 2 * (T + LD + 2)
  let K1 := (128 * (T + 2) * T) ^ 2
  let BIG := 16 * (T + 1) * (d + 1) * (LD + 1) * (Ns + 1) * (c.D0 + 1)
  let K2 := BIG ^ c.kSG
  let maxit := T + 8 * LT + 10
  ⟨L, D, na, nb, LD, LT, Ns, K1, BIG, K2, maxit⟩

noncomputable def mkAP (c : Consts) (d T : ℕ) (G R δ : ℝ) : AP :=
  let N := mkNat c d T δ
  let Lr : ℝ := N.L
  let Tr : ℝ := T
  let a : ℝ := (N.na : ℝ) / N.D
  let b : ℝ := (N.nb : ℝ) / N.D
  let s : ℝ := 1 + 1 / Lr
  let thr : ℝ := Tr ^ (-(1 / a))
  let R1 : ℝ := Tr ^ (1 - 1 / a)
  let Rb : ℝ := Tr ^ (1 / b - 1 / a)
  let mu : ℝ := Rb ^ 2 / R1 ^ 2
  let eta : ℝ := Rb ^ 2 / (R1 * Real.sqrt Lr)
  let Psi : ℝ := 1 + Real.sqrt Lr * (Real.log (2 * Tr)) ^ (1 - 1 / b)
  let eps : ℝ := c.cE * (Tr ^ (-(1 / a)) * Tr ^ (1 / b) * Tr ^ (-(1 / 2 : ℝ))) * Psi
  let Mtot : ℝ := Tr * N.Ns * d
  let theta : ℝ := Real.sqrt (2 * (Real.log (4 * Mtot) + Real.log (1 / δ)))
  let sig : ℝ := eps * Rb / 64
  let rho : ℝ := 2 * R1
  let dr : ℝ := d
  let Fr : ℝ := dr * rho ^ 2 + 2 * theta * Real.sqrt dr * rho
  let M : ℝ := Fr / sig + 1
  let LPhi : ℝ := 2 * dr * rho + Real.sqrt dr * theta + M * (Tr + 4) * Real.sqrt (2 * dr)
  let step : ℝ := 2 * rho / (LPhi * Real.sqrt N.K2)
  { sp := ⟨a, b, s, R1, Rb, mu, eta, rho, M, step, N.K2, sig, thr⟩,
    a1 := N.na == N.D,
    exA := (N.D : ℝ) / ((N.na : ℝ) - N.D),
    T := T, eps := eps, K1 := N.K1, etaMW := 1 / (128 * (Tr + 2) * Tr),
    Ns := N.Ns, theta := theta, maxit := N.maxit, G := G, R := R }

structure Consts.WF (c : Consts) : Prop where
  pr1 : 1 ≤ c.pr
  prq : c.pr ≤ c.qr
  qr2 : c.qr ≤ 2
  qr1 : 1 < c.qr
  q2 : c.q2 = true → c.qr = 2
  D0 : 2 ≤ (c.qr - 1) * c.D0
  cE : 1 ≤ c.cE
  kSG : 100 ≤ c.kSG

def Consts.Fits (c : Consts) (p q : ℝ≥0∞) : Prop :=
  c.pr = p.toReal ∧ c.qr = (min q 2).toReal ∧ (c.q2 = true ↔ 2 ≤ q)

noncomputable def aFinal (c : Consts) (d T : ℕ) (G R δ : ℝ) (O : Oracle d) (ω : Tape) : AState d :=
  aRun (mkAP c d T G R δ) O ω (mkAP c d T G R δ).maxit

end NSI
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI

variable {d : ℕ}

def Ba (e : ℝ) : Set (Vec d) := {x | nrm e x ≤ 1}

def levelK (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) : Set (Vec d) :=
  {x | nrm P.a x ≤ 1 ∧ ∀ i < n, cutVal C i x ≤ h}

def liftK (P : SP) (K : Set (Vec d)) : Set (Vec d × Vec d) :=
  {w | w.1 + w.2 ∈ K ∧ nrm 1 w.1 ≤ P.R1 ∧ nrm P.b w.2 ≤ P.Rb}

def IsOpt (P : SP) (K : Set (Vec d)) (g : Vec d) (w : Vec d × Vec d) : Prop :=
  w ∈ liftK P K ∧ ∀ w' ∈ liftK P K, Fobj P g w.1 w.2 ≤ Fobj P g w'.1 w'.2

noncomputable def wstar (P : SP) (K : Set (Vec d)) (g : Vec d) : Vec d × Vec d := by
  classical
  exact if h : ∃ w, IsOpt P K g w then Classical.choose h else (0, 0)

noncomputable def xstar (P : SP) (K : Set (Vec d)) (g : Vec d) : Vec d :=
  (wstar P K g).1 + (wstar P K g).2

noncomputable def cK (P : SP) (K : Set (Vec d)) : Vec d := ∫ g, xstar P K g ∂(gaussian d)

noncomputable def chat (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y : Vec d) : Vec d :=
  ∫ g, solveSample P n C h Γ y g ∂(gaussian d)

def LiftOK (P : SP) (d H : ℕ) : Prop :=
  1 ≤ P.a ∧ P.a ≤ P.b ∧ P.b ≤ 2 ∧ 1 < P.b ∧ P.s = 1 + 1 / L d ∧
  P.R1 = (H : ℝ) ^ (1 - 1 / P.a) ∧ P.Rb = (H : ℝ) ^ (1 / P.b - 1 / P.a) ∧
  P.mu = P.Rb ^ 2 / P.R1 ^ 2 ∧ P.eta = P.Rb ^ 2 / (P.R1 * Real.sqrt (L d)) ∧
  P.thr = (H : ℝ) ^ (-(1 / P.a))

def SlaterOK (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y : Vec d) : Prop :=
  nrm 1 (slaterLift P Γ y).1 ≤ P.R1 - P.sig ∧
  nrm P.b (slaterLift P Γ y).2 ≤ P.Rb - P.sig ∧
  nrm P.a ((slaterLift P Γ y).1 + (slaterLift P Γ y).2) ≤ 1 - P.sig ∧
  ∀ i < n, cutVal C i ((slaterLift P Γ y).1 + (slaterLift P Γ y).2) ≤ h - P.sig

structure CData (d : ℕ) where
  n : ℕ
  C : ℕ → Vec d × ℝ
  h : ℝ
  Γ : ℝ
  y : Vec d

noncomputable def centerData (P : AP) (s : AState d) : Option (CData d) :=
  if s.done then none else
  if s.inPh = false ∧ s.upper - s.lower ≤ P.eps then none else
  let s1 := startPhase s
  let cr := cert s1.n s1.C P.a1 P.exA s1.upper s1.lower P.etaMW P.K1
  if s1.l0 + s1.gap / 8 ≤ cr.1 then none else
  if P.T ≤ s1.n then none else
  some ⟨s1.n, s1.C, s1.l0 + s1.gap / 4, s1.gap, cr.2.2⟩

noncomputable def avgS (P : AP) (D : CData d) (blk : ℕ → Vec d) : Vec d :=
  (1 / (P.Ns : ℝ)) • ∑ j ∈ Finset.range P.Ns, solveSample P.sp D.n D.C D.h D.Γ D.y (blk j)

def GoodCenter (P : AP) (D : CData d) (blk : ℕ → Vec d) : Prop :=
  (∀ j < P.Ns, supAbs (blk j) ≤ P.theta) ∧
  (SlaterOK P.sp D.n D.C D.h D.Γ D.y →
    nrm P.sp.b (avgS P D blk - chat P.sp D.n D.C D.h D.Γ D.y) ≤ P.eps / 64)

def GoodRun (P : AP) (O : Oracle d) (ω : Tape) : Prop :=
  ∀ k < P.maxit, ∀ D, centerData P (aRun P O ω k) = some D →
    GoodCenter P D (blockOf P.Ns (D.n - 1) ω)

def MovBound (β Cm : ℝ) : Prop :=
  ∀ (d H : ℕ), 0 < d → 1 ≤ H → ∀ P : SP, LiftOK P d H → 1 + β ≤ P.b →
  ∀ K : ℕ → Set (Vec d),
    (∀ t ≤ H, (K t).Nonempty ∧ IsCompact (K t) ∧ Convex ℝ (K t) ∧ K t ⊆ Ba P.a) →
    (∀ t < H, K (t + 1) ⊆ K t) →
    ∑ t ∈ Finset.range H, nrm P.b (cK P (K (t + 1)) - cK P (K t)) ≤
      Cm * (H : ℝ) ^ (1 / P.b - 1 / P.a + 1 / 2) *
        (1 + Real.sqrt (L d) * Real.log (2 * (H : ℝ)) ^ (1 - 1 / P.b))

end NSI
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI

variable {d : ℕ}

end NSI
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI

variable {d : ℕ}

def encHistA (h : History d) : ℕ × (ℕ → Vec d × (ℝ × Vec d)) :=
  (h.length, fun i => match h[i]? with
    | some o => (o.point, o.answer.val, o.answer.grad)
    | none => (0, 0, 0))

def AState.enc (s : AState d) :
    ℕ × (ℕ → Vec d × ℝ) × ℝ × ℝ × Vec d × Bool × ℝ × ℝ × Bool × (ℕ × (ℕ → Vec d × (ℝ × Vec d))) :=
  (s.n, s.C, s.lower, s.upper, s.best, s.inPh, s.l0, s.gap, s.done, encHistA s.hist)

instance instMeasurableSpaceAState : MeasurableSpace (AState d) :=
  MeasurableSpace.comap AState.enc inferInstance

def CData.enc (D : CData d) : ℕ × (ℕ → Vec d × ℝ) × ℝ × ℝ × Vec d := (D.n, D.C, D.h, D.Γ, D.y)

instance instMeasurableSpaceCData : MeasurableSpace (CData d) :=
  MeasurableSpace.comap CData.enc inferInstance

def CData.dflt : CData d := ⟨0, fun _ => (0, 0), 0, 0, 0⟩

end NSI
end


