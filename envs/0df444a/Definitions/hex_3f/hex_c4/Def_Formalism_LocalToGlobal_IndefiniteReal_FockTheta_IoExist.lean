-- Prove2me | Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T15:33:56.579123+00:00
-- url     : https://prove2.me/theorems/3fc4b69b-0cd7-5a9f-9157-e89defff82fe
-- title:
--   Io Exist
-- statement:
--   Definitions and structural lemmas for Io Exist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
namespace Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Blocks
variable {m : ℕ}
def blk1 (p : D.what₂.Tau → ℕ) (k : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) : complexSquareMatrixFamily D p :=
  fun τ => Matrix.of fun i j => if h : (i : ℕ) < m ∧ (j : ℕ) < m then k τ ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
def blk2 (p : D.what₂.Tau → ℕ) (k : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) : complementBlockMatrixFamily D m p :=
  fun τ => Matrix.of fun i j =>
    k τ ⟨p τ + (i : ℕ), by have := i.isLt; omega⟩ ⟨p τ + (j : ℕ), by have := j.isLt; omega⟩
open Classical in

def kAt (τ : D.what₂.Tau) (k : Matrix (Fin m) (Fin m) ℂ) : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ :=
  Function.update (fun _ => 1) τ k
end Blocks
def hOf (θ : InfFam D) (V : HSp D) (BV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (u : GA D V) :
    HFam D V.rank :=
  fun τ => (BV τ)⁻¹ * infMat D.sp.cm.sig V.gram (θ τ) u * BV τ
open Classical in

def IoPi (θ : InfFam D) (V W : HSp D) {S' : D.what₂.Tau → SPar} (M : DSModel W S') (c : CoefA V)
    (BV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (p : D.what₂.Tau → ℕ) (a : ℤ) (e : D.what₂.Tau → ℤ)
    (Δ : PolF D W.rank V.rank) : Prop :=
  ∃ io : LowT M →ₗ[ℂ] c.W →ₗ[ℂ] PolF D W.rank V.rank,
    (∀ u ∈ GinfC V, ∀ x w, io x (c.ρ u w) =
      piAct p a e (fun _ => 1) (fun _ => 1) (hOf θ V BV u) (io x w)) ∧
    (∀ τ, ∀ k ∈ Formalism.REAL.Kset (M.ε τ), ∀ (v : ∀ ρ, lowT M ρ) (u : lowT M τ),
      ((u : M.sm τ) : M.H τ) = M.σ τ k ((v τ : M.sm τ) : M.H τ) → ∀ w,
        io (PiTensorProduct.tprod ℂ (Function.update v τ u)) w =
          piAct p a e (blk1 p (kAt τ k)) (blk2 p (kAt τ k)) (fun _ => 1) (io (PiTensorProduct.tprod ℂ v) w)) ∧
    ∃ (v : ∀ ρ, lowT M ρ) (w : c.W), (∀ ρ, ‖((v ρ : M.sm ρ) : M.H ρ)‖ = 1) ∧ ‖w‖ = 1 ∧
      io (PiTensorProduct.tprod ℂ v) w = Δ
def KVWeightAt (N p n : ℕ) (κ : ℚ) (ap am : ℕ → ℕ) (Λ : Fin N → ℝ) : Prop :=
  p ≤ N ∧ Antitone ap ∧ Antitone am ∧ (∀ i, p ≤ i → ap i = 0) ∧ (∀ b, N - p ≤ b → am b = 0) ∧
    ((Finset.range p).filter (fun i => ap i ≠ 0)).card + ((Finset.range (N - p)).filter (fun b => am b ≠ 0)).card ≤ n ∧
    ∀ a : Fin N, Λ a =
      if (a : ℕ) < p then (ap a : ℝ) + (n : ℝ) / 2 + (κ : ℝ)
      else -(am (N - 1 - a) : ℝ) - (n : ℝ) / 2 + (κ : ℝ)
def nuDelta (n m : ℕ) (p : D.what₂.Tau → ℕ) (e : D.what₂.Tau → ℤ) (ap am : D.what₂.Tau → ℕ → ℕ) (τ : D.what₂.Tau)
    (c : Fin n) : ℤ :=
  -(ap τ c : ℤ) + (am τ (n - 1 - c) : ℤ) - dExp m p e τ
def IsCWt (θ : InfFam D) (V : HSp D) (BV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (c : CoefA V)
    (μ : D.what₂.Tau → Fin V.rank → ℤ) (w : c.W) : Prop :=
  ∀ u ∈ GinfC V, ∀ t : D.what₂.Tau → Fin V.rank → ℂ, (∀ τ i, ‖t τ i‖ = 1) →
    (∀ τ, hOf θ V BV u τ = Matrix.diagonal (t τ)) → c.ρ u w = (∏ τ, ∏ i, t τ i ^ μ τ i) • w
def CoefLowWt (θ : InfFam D) (V : HSp D) (BV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (c : CoefA V)
    (ν : D.what₂.Tau → Fin V.rank → ℤ) : Prop :=
  (∃ w, w ≠ 0 ∧ IsCWt θ V BV c ν w) ∧
    ∀ μ w, w ≠ 0 → IsCWt θ V BV c μ w → ∀ τ, ∃ r : Fin V.rank → Fin V.rank → ℕ, (∀ a b, r a b ≠ 0 → a < b) ∧
      ∀ i, μ τ i - ν τ i = ∑ a, ∑ b, (r a b : ℤ) * ((if i = a then 1 else 0) - (if i = b then 1 else 0))
def IoPiExists (D : D7) : Prop :=
  ∀ (θ : InfFam D) (V W : HSp D) {S' : D.what₂.Tau → SPar} (M : DSModel W S') (c : CoefA V)
    (BV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (p : D.what₂.Tau → ℕ) (a : ℤ) (e : D.what₂.Tau → ℤ)
    (ap am : D.what₂.Tau → ℕ → ℕ),
    IsInfFam θ → (∀ τ, (gramAt D V τ).PosDef) → 2 * a = (V.rank : ℤ) → Odd W.rank →
    (∀ τ, (BV τ)ᴴ * gramAt D V τ * BV τ = 1) → c.Is →
    (∀ τ, (∀ i, M.ε τ i = decide ((i : ℕ) < p τ)) ∧
      KVWeightAt W.rank (p τ) V.rank (-(e τ : ℚ)) (ap τ) (am τ) (Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ))) →
    CoefLowWt θ V BV c (nuDelta V.rank W.rank p e ap am) →
    IoPi θ V W M c BV p a e (delta p (fun τ => W.rank - p τ) ap am)
def FockEquivOfReal (D : D7) : Prop :=
  LineAtExists D →
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ))
    (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ)
    (BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (BT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ)
    (p : D.what₂.Tau → ℕ) (a : ℤ) (e : D.what₂.Tau → ℤ),
    IsStdChar D ψ (-1) → RealAtO ψ S T χS χT om → FockEquiv ψ θ S T χS χT om sS sT BS BT p a e
open Formalism.IndefR.FockModel₂ in

def IoPiFromHW (D : D7) : Prop :=
  ∀ (θ : InfFam D) (V W : HSp D) {S' : D.what₂.Tau → SPar} (M : DSModel W S') (c : CoefA V)
    (BV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (p : D.what₂.Tau → ℕ) (a : ℤ) (e : D.what₂.Tau → ℤ)
    (ap am : D.what₂.Tau → ℕ → ℕ) (Δ : PolF D W.rank V.rank),
    IsInfFam θ → (∀ τ, (gramAt D V τ).PosDef) → 2 * a = (V.rank : ℤ) → Odd W.rank →
    (∀ τ, (BV τ)ᴴ * gramAt D V τ * BV τ = 1) → c.Is →
    (∀ τ, (∀ i, M.ε τ i = decide ((i : ℕ) < p τ)) ∧
      KVWeightAt W.rank (p τ) V.rank (-(e τ : ℚ)) (ap τ) (am τ) (Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ))) →
    CoefLowWt θ V BV c (nuDelta V.rank W.rank p e ap am) →
    Δ ≠ 0 →
    (∀ (t₁ : ∀ τ, Fin (p τ) → ℂ) (t₂ : ∀ τ, Fin (W.rank - p τ) → ℂ) (t : D.what₂.Tau → Fin V.rank → ℂ),
      (∀ τ i, ‖t₁ τ i‖ = 1) → (∀ τ j, ‖t₂ τ j‖ = 1) → (∀ τ i, ‖t τ i‖ = 1) →
      piAct p a e (fun τ => Matrix.diagonal (t₁ τ)) (fun τ => Matrix.diagonal (t₂ τ)) (fun τ => Matrix.diagonal (t τ)) Δ =
        (∏ τ, (∏ i, t₁ τ i ^ ((ap τ i : ℤ) + a - e τ)) * (∏ j, t₂ τ j ^ (-(am τ j : ℤ) - a - e τ)) *
          ∏ i, t τ i ^ nuDelta V.rank W.rank p e ap am τ i) • Δ) →
    (∀ (u₁ : complexSquareMatrixFamily D p) (u₂ : complementBlockMatrixFamily D W.rank p) (u : HFam D V.rank), (∀ τ, IsUpperUni (u₁ τ)) →
      (∀ τ, IsUpperUni (u₂ τ)) → (∀ τ, IsLowerUni (u τ)) → piAct p a e u₁ u₂ u Δ = Δ) →
    IoPi θ V W M c BV p a e Δ
section Lemmas
variable {m n : ℕ}
end Lemmas
section Transfer
variable {m : ℕ}
end Transfer
section Elems
variable {V W : HSp D} {S' : D.what₂.Tau → SPar}
end Elems
section Extremal
variable {m n : ℕ}
def dScal (p : D.what₂.Tau → ℕ) (t₁ : ∀ τ, Fin (p τ) → ℂ) (t₂ : ∀ τ, Fin (m - p τ) → ℂ) (t : D.what₂.Tau → Fin n → ℂ)
    (x : FVar D m n) : ℂ :=
  if h : (x.2.1 : ℕ) < p x.1 then (t x.1 x.2.2)⁻¹ * t₁ x.1 ⟨x.2.1, h⟩
  else t x.1 x.2.2 * starRingEnd ℂ (t₂ x.1 ⟨(x.2.1 : ℕ) - p x.1, by have := x.2.1.isLt; omega⟩)
def rowP (t : D.what₂.Tau → Fin n → ℂ) (τ : D.what₂.Tau) (α : ℕ) : ℂ := if h : α < n then (t τ ⟨α, h⟩)⁻¹ else 1
def colP (p : D.what₂.Tau → ℕ) (t₁ : ∀ τ, Fin (p τ) → ℂ) (τ : D.what₂.Tau) (β : ℕ) : ℂ :=
  if h : β < p τ then t₁ τ ⟨β, h⟩ else 1
def rowM (t : D.what₂.Tau → Fin n → ℂ) (τ : D.what₂.Tau) (r : ℕ) : ℂ := if h : r < n then t τ ⟨n - 1 - r, by omega⟩ else 1
def colM (p : D.what₂.Tau → ℕ) (t₂ : ∀ τ, Fin (m - p τ) → ℂ) (τ : D.what₂.Tau) (β : ℕ) : ℂ :=
  if h : β < m - p τ then starRingEnd ℂ (t₂ τ ⟨β, h⟩) else 1
end Extremal
section Assembly
variable {V W : HSp D} {S' : D.what₂.Tau → SPar}
end Assembly
end Formalism.IndefR.Fock.IoExist
end


