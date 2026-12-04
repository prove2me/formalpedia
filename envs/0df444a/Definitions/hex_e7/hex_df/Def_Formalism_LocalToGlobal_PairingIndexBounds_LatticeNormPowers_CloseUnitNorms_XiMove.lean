-- Prove2me | Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:38:07.076742+00:00
-- url     : https://prove2.me/theorems/e7df5d67-d250-5475-9b9e-5d35e18f9100
-- title:
--   Xi Move
-- statement:
--   Definitions and structural lemmas for Xi Move, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_03.hex_1c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_conj_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
section Places
variable (D : D7)
def cjK : D.host.K →+* D.host.K :=
  ((D.host.conj : D.host.E →+* D.host.E).comp (algebraMap D.host.K D.host.E)).codRestrict D.host.K
    (fun a => conj_mem D a.2)
def fK : D.host.K →+* ℂ := D.host.φ₀.comp (algebraMap D.host.K D.host.E)
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
def tK : D.host.K →+* ℂ_[p] := (Lp D lam).comp (algebraMap D.host.K D.host.E)
def tKc : D.host.K →+* ℂ_[p] := (tK D lam).comp (cjK D)
def Ip (a : D.host.K) : Prop := ‖tK D lam a‖ ≤ 1 ∧ ‖tKc D lam a‖ ≤ 1
end Places
section Approx
variable (D : D7) {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
end Approx
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
section Bounds
variable (D : D7) {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
def Bd (a : D.host.K) (e1 e2 : ℤ) : Prop :=
  ‖tK D lam a‖ ≤ (p : ℝ) ^ e1 ∧ ‖tKc D lam a‖ ≤ (p : ℝ) ^ e2
variable {D lam}
end Bounds
section LBs
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable (D cc δ) in

def cv {r : ℕ} (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (ξ : Fin r → D.host.K) : VC D N N' :=
  ∑ i, fK D (ξ i) • ee D cc δ b i
variable (D cc δ) in

structure LB (p : ℕ) (La' : AddSubgroup (VC D N N')) {r : ℕ}
    (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) : Prop where
  int : ∀ x ∈ La', ∀ y ∈ La', ∃ k : ℤ, (Hf D (tor0 D cc δ) x y).im = k
  sd : ∀ v, (∀ y ∈ La', ∃ k : ℤ, (Hf D (tor0 D cc δ) v y).im = k) → v ∈ La'
  ok : ∀ (κ : 𝓞 D.host.K) (v : VC D N N'), v ∈ La' → fK D (κ : D.host.K) • v ∈ La'
  mem : ∀ i, ee D cc δ b i ∈ La'
  loc : ∀ v ∈ La', ∃ s : ℕ, Nat.Coprime s p ∧ ∃ κ : Fin r → 𝓞 D.host.K,
    (s : ℂ) • v = cv D cc δ b (fun i => (κ i : D.host.K))
  li : ∀ ξ : Fin r → D.host.K, cv D cc δ b ξ = 0 → ξ = 0
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {La' : AddSubgroup (VC D N N')} {r : ℕ}
  {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
end LBs
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
section Dual
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {r : ℕ}
end Dual
section Comm
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end Comm
section Rat
variable {p : ℕ} [hp : Fact p.Prime] {r : ℕ}
end Rat
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
section ZC
variable {p : ℕ} [hp : Fact p.Prime]
def zcH : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
end ZC
section Ctxs
variable {N N' : ℕ}
structure Ctx (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
    (La₁ La : AddSubgroup (VC D N N')) {r : ℕ} (b₁ b : Fin r → Matrix (Fin N') (Fin N) D.host.E)
    (c d : Fin r → Fin r → D.host.K) (n : ℕ) (ε : 𝓞 D.host.K) (Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ)
    (Np : ℕ) : Prop where
  h₁ : LB D cc δ p La₁ b₁
  h : LB D cc δ p La b
  com1 : ∀ v ∈ La, ((p : ℂ) ^ Np) • v ∈ La₁
  com2 : ∀ v ∈ La₁, ((p : ℂ) ^ Np) • v ∈ La
  hc : ∀ j, ee D cc δ b j = cv D cc δ b₁ (fun i => c i j)
  hd : ∀ i, ee D cc δ b₁ i = cv D cc δ b (fun j => d j i)
  cb : ∀ i j, ‖tKc D lam (c i j)‖ ≤ 1
  id : IsIdem D lam (2 * n + 2) ε
  fm : FactorsMod n Φ
  phi1 : ∀ a, (∃ x : Fin r → ℤ_[p], ∀ i, zcH (a i) = ∑ j, tKc D lam (c i j) * zcH (x j)) → Φ a = 1
  phi0 : ∀ a, (¬ ∃ x : Fin r → ℤ_[p], ∀ i, zcH (a i) = ∑ j, tKc D lam (c i j) * zcH (x j)) → Φ a = 0
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {p : ℕ} [hp : Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
  {La₁ La : AddSubgroup (VC D N N')} {r : ℕ} {b₁ b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
  {c d : Fin r → Fin r → D.host.K} {n : ℕ} {ε : 𝓞 D.host.K} {Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ} {Np : ℕ}
end Ctxs
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
section PTs
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
def PT (p : ℕ) (S : AddSubgroup V) (x : V) : Prop := ∃ k : ℕ, ((p : ℂ) ^ k) • x ∈ S
end PTs
section Claims
variable {N N' : ℕ}
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {p : ℕ} [hp : Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
  {La₁ La : AddSubgroup (VC D N N')} {r : ℕ} {b₁ b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
  {c d : Fin r → Fin r → D.host.K} {n : ℕ} {ε : 𝓞 D.host.K} {Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ} {Np : ℕ}
variable (D) in

def lyc (p n : ℕ) (ε : 𝓞 D.host.K) (y : Fin r → Fin (p ^ n)) : Fin r → D.host.K :=
  fun i => ((ε : D.host.K) * ((p : D.host.K) ^ n)⁻¹) * ((y i : ℕ) : D.host.K)
variable (D) in

def vac {m : ℕ} (a : Fin r → Fin m) : Fin r → D.host.K := fun i => ((a i : ℕ) : D.host.K)
end Claims
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
section Exp
def Ex (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
end Exp
section CharSums
variable {N N' : ℕ}
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {p : ℕ} [hp : Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
  {La₁ La : AddSubgroup (VC D N N')} {r : ℕ} {b₁ b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
  {c d : Fin r → Fin r → D.host.K} {n : ℕ} {ε : 𝓞 D.host.K} {Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ} {Np : ℕ}
def PhiR (Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ) (a : Fin r → Fin (p ^ n)) : ℂ :=
  Φ (fun i => ((a i : ℕ) : ℤ_[p]))
def Ssum (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (b₁ : Fin r → Matrix (Fin N') (Fin N) D.host.E)
    (ε : 𝓞 D.host.K) (Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ) (sg : ℤ) (y : Fin r → Fin (p ^ n)) : ℂ :=
  ∑ a : Fin r → Fin (p ^ n), PhiR Φ a *
    Ex ((sg : ℝ) * (Hf D (tor0 D cc δ) (cv D cc δ b₁ (lyc D p n ε y)) (cv D cc δ b₁ (vac D a))).im)
end CharSums
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
section Final
variable {N N' : ℕ}
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {p : ℕ} [hp : Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
  {La₁ La : AddSubgroup (VC D N N')} {r : ℕ} {b₁ b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
  {c d : Fin r → Fin r → D.host.K} {n : ℕ} {ε : 𝓞 D.host.K} {Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ} {Np : ℕ}
end Final
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace Formalism.L2.PairingIndexBounds.Xf
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP Formalism.L2.PairingIndexBounds.Xf.XiMoveP
end Formalism.L2.PairingIndexBounds.Xf


