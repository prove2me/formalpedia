-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm.base_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:50:32.295453+00:00
-- url     : https://prove2.me/submissions/38477ffb-d637-4989-89dc-168b90ca5060

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_d2.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecondStatement
import Definitions.hex_f1.hex_46.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFourthStatement
import Definitions.hex_03.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartNinth
import Theorems.hex_31.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_comp_zero
import Theorems.hex_62.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_diff_div
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_base_inj
import Theorems.hex_9e.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_wPhi_base
import Theorems.hex_81.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_coord_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {M : FlagModel y Ψ N j} {n d : ℕ}
  {Rb : AnLogRes (mCoordIdeal M.x) ⊤ n} {τ : Ψ} {a b : Fin N} {k₀ : K} {ca cb : Fin N}
  {F : FrameData ι Ψ N M.Ω M.blk} {kb : Fin Rb.A.n} {V : Set (Fin n → ℂ)}
  {bl : (Fin n → ℂ) → (Σ k, baseIdx ι M.blk k) → ℂ} {r : ((Σ k, baseIdx ι M.blk k) → ℂ) → Rb.X}
  {h : Ψ → Matrix (Fin N) (Fin N) ℂ} {ε : Fin n ⊕ LowIdx Ψ N j ⊕ Unit ≃ Fin (d + 2)}
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm
theorem _root_.solution (hc : IsWCtx M Rb τ a b k₀ ca cb d F kb V bl r h) {w : Fin (d + 2) → ℂ} (hw : w ∈ wD ε V)
    (p : (o : Option K) → ι (o.getD k₀)) (hp : ∀ o, wPhi M F bl h ε k₀ τ ca cb w ⟨o, p o⟩ ≠ 0)
    {D : (Fin (d + 2) → ℂ) →L[ℂ] (Σ o : Option K, ι (o.getD k₀)) → ℂ}
    (hD : HasFDerivAt (fun w' => affCoord p (wPhi M F bl h ε k₀ τ ca cb w')) D w)
    {v : Fin (d + 2) → ℂ} (hv : D v = 0) : wB ε v = 0 := by
  have hb : IsBaseChart M Rb F kb V bl := hc.2.2.2.2.2.2.2.1
  have hne : ∀ k : NonPluckerBlocks M.blk, bl (wB ε w) ⟨k, p (some k.1)⟩ ≠ 0 := fun k => by
    have := hp (some k.1)
    rwa [wPhi_base] at this
  have hbd : ∀ q, DifferentiableAt ℂ (fun u => bl u q) (wB ε w) := fun q =>
    (hb.2.2.1 q _ hw).differentiableAt
  have hB : DifferentiableAt ℂ (fun u' => affCoord (fun k : NonPluckerBlocks M.blk => p (some k.1)) (bl u')) (wB ε w) :=
    differentiableAt_pi.2 fun q => diff_div (hbd q) (hbd _) (hne q.1)
  have hinj := base_inj hc hw (fun k : NonPluckerBlocks M.blk => p (some k.1)) hne
  have hz := comp_zero (W := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (ε (Sum.inl i)))
    (e := fun q : Σ k, baseIdx ι M.blk k => (⟨some q.1.1, q.2⟩ : Σ o : Option K, ι (o.getD k₀)))
    (fun w' q => coord_base p w' q) hD hB hv
  have hm : wB ε v ∈ (fderiv ℂ (fun u' => affCoord (fun k : NonPluckerBlocks M.blk => p (some k.1)) (bl u')) (wB ε w)).ker := hz
  rw [hinj] at hm
  exact hm
end GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm
