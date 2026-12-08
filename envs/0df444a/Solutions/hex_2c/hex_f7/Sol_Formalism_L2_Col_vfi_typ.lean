-- Prove2me | solution 1 for Formalism.L2.Col.vfi_typ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T05:44:40.70147+00:00
-- url     : https://prove2.me/submissions/fcb546b5-69a9-4e53-bc11-aa0c72180d65

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {X : Fields} {n : ℕ} [NeZero n] {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (hc : CMData X.F X.E) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (lam : X.Tau → DomWeight n) (Lf : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)
  (c₀ : DiaG X.E ST) {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 X.F))}
  (L : StepLevel X.F X.E hc.sig (1 : Matrix (Fin n) (Fin n) X.E) T f bad)
namespace Formalism.L2.Col
theorem _root_.solution (κ : levU hc n ST SG Λ.grp) :
    ((levTyp ((Units.map σ₀.toMonoidHom).comp Λ.chr) κ : ℂˣ) : ℂ) =
      σ₀ ((Λ.chr (levRed hc n ST SG Λ.grp κ⁻¹) : X.Kˣ) : X.K) := by
  unfold levTyp levChr
  rw [MonoidHom.inv_apply, ← map_inv]
  rfl
end Formalism.L2.Col
