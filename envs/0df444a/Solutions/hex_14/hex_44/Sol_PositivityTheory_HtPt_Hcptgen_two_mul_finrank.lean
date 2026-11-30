-- Prove2me | solution 1 for PositivityTheory.HtPt.Hcptgen.two_mul_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:58:34.369528+00:00
-- url     : https://prove2.me/submissions/bacf9bbd-7f94-4b5b-acf2-35fd64c1a62b

import Mathlib
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_57.hex_20.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HcptgenGen
import Theorems.hex_12.hex_4e.Thm_PositivityTheory_HtPt_Hcptgen_eig_generic
import Theorems.hex_8e.hex_8a.Thm_PositivityTheory_HtPt_Hcptgen_finrank_Vgen
import Theorems.hex_90.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_labelEmb_injective
import Theorems.hex_af.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_labelHom_bijective
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_49.hex_69.Thm_GlobalTheory_IsSymplecticBasisOfType_finrank_eq
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_5f.hex_53.Thm_GlobalTheory_datum_finrank_int
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_8e.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HermitianExtension_finrank_eq_7a942c89c61a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Hcptgen
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
namespace PositivityTheory.HtPt.Hcptgen
theorem _root_.solution : 2 * Module.finrank Ω 𝔐.Li = Module.finrank ℤ D.La := by
  classical
  have hchar : CharZero Ω := charZero_of_injective_ringHom 𝔐.cst.injective
  have hinj : Function.Injective 𝔐.emb := by
    intro s s' h
    refine HodgeBasic.labelEmb_injective c (RingHom.ext fun a => 𝔐.cst.injective ?_)
    exact congrArg (fun m : 𝓞 E →+* Ω => m a) h
  letI : Fintype (CMType H) := Fintype.ofFinite _
  have hcard : Fintype.card (CMType H ⊕ CMType H) = Module.finrank ℚ E := by
    rw [Fintype.card_of_bijective (HodgeBasic.labelHom_bijective H), Embeddings.card]
  have hint : DirectSum.IsInternal 𝔐.Vgen := eig_generic Ω 𝔐.Li E 𝔐.ρ (CMType H ⊕ CMType H) 𝔐.emb hinj hcard
  haveI := fun s => (finrank_Vgen 𝔐 s).1
  have h1 : Module.finrank Ω 𝔐.Li = ∑ s, labelRk D s := by
    rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝔐.Vgen) hint).finrank_eq, Module.finrank_directSum]
    exact Finset.sum_congr rfl fun s _ => (finrank_Vgen 𝔐 s).2
  rw [h1, GlobalTheory.datum_finrank_int D, ← hcard, Fintype.sum_sum_type, Fintype.card_sum, ← two_mul,
    Nat.mul_div_cancel_left _ two_pos]
  simp [labelRk]
  ring
end PositivityTheory.HtPt.Hcptgen
