-- Prove2me | Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:48:30.891584+00:00
-- url     : https://prove2.me/theorems/5f5523c0-a65f-523d-9a92-a40535b511db
-- title:
--   Om Heightslock G
-- statement:
--   Definitions and structural lemmas for Om Heightslock G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/OmHeightslockG.lean

import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.BMx
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
def blockG {p q : ℕ} (Γ : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) : Matrix (Fin (p + q)) (Fin (p + q)) ℂ :=
  (Matrix.fromBlocks (omBlock Γ)ᵀ⁻¹ 0 0 (wBlock Γ)).submatrix (blockEquiv p q).symm (blockEquiv p q).symm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {M : FlagModel y (CMType H) (D.p + D.q) D.p} {𝔐 : HodgeCpt Y S M.x}
open Classical in

def dualFam (tie : FlagTie M 𝔐) (F : FrameData ι (CMType H) (D.p + D.q) M.Ω M.blk) (τ : CMType H) :
    Fin D.q → 𝔐.Vgen (.inr τ) :=
  if h : ∃ v : Fin D.q → 𝔐.Vgen (.inr τ), ∀ a b, tie.omFrame F τ a (v b) = if a = b then 1 else 0 then h.choose
  else 0
theorem wFrame_mem (tie : FlagTie M 𝔐) (F : FrameData ι (CMType H) (D.p + D.q) M.Ω M.blk) (τ : CMType H)
    (a : Fin D.p) : tie.wFrame F τ a ∈ 𝔐.Vgen (.inl τ) := by
  unfold FlagTie.wFrame colFrame
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (tie.eW τ b).2
def gbS (tie : FlagTie M 𝔐) (F : FrameData ι (CMType H) (D.p + D.q) M.Ω M.blk) (τ : CMType H) :
    Fin (D.p + D.q) → ↥(𝔐.Vgen (.inl τ) ⊔ 𝔐.Vgen (.inr τ)) := fun i =>
  Sum.elim (fun a => ⟨(dualFam tie F τ a : 𝔐.Li), Submodule.mem_sup_right (dualFam tie F τ a).2⟩)
    (fun a => ⟨tie.wFrame F τ a, Submodule.mem_sup_left (wFrame_mem tie F τ a)⟩) ((blockEquiv D.p D.q).symm i)
def gb (tie : FlagTie M 𝔐) (F : FrameData ι (CMType H) (D.p + D.q) M.Ω M.blk) (τ : CMType H) :
    Fin (D.p + D.q) → 𝔐.Li := fun i => (gbS tie F τ i : 𝔐.Li)
def baseGram (tie : FlagTie M 𝔐) (F : FrameData ι (CMType H) (D.p + D.q) M.Ω M.blk) (τ : CMType H) {n : ℕ}
    (Rb : AnLogRes (mCoordIdeal M.x) ⊤ n) (x : Rb.X) : Matrix (Fin (D.p + D.q)) (Fin (D.p + D.q)) ℂ :=
  HodgeMetric.gramFn 𝔐 (gb tie F τ) (Rb.lift x x)
end GlobalTheory.CompanionTheory.Ar.PB.BMx


