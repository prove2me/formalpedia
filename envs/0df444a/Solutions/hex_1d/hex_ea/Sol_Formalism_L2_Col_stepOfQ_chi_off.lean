-- Prove2me | solution 1 for Formalism.L2.Col.stepOfQ_chi_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:15.993766+00:00
-- url     : https://prove2.me/submissions/f11c731d-fd4e-45dd-b19d-67fb9aad997b

import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_e6.hex_f8.Def_Formalism_LocalToGlobal_Columns_TwQDefs
import Definitions.hex_bc.hex_d8.Def_Formalism_LocalToGlobal_Columns_TwQThetaOpen
import Definitions.hex_39.hex_e8.Def_Formalism_LocalToGlobal_Columns_TwQLev
import Theorems.hex_15.hex_39.Thm_Formalism_L2_Col_chiQ_eq_one_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn underPl)
open Formalism.UG
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [Field K]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {Θ : LevQFam E K n Q}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
variable (q : QLoc hc n Q Θ) (H : Subgroup (GLG E n SG))
variable {π : 𝓞 E} {T f : ℕ} (Hw : ∀ w : SG, Subgroup (GL (Fin n) (𝓞 E ⧸ w.1.asIdeal)))
variable (q : QLoc hc n Q Θ)
variable (hc n)
namespace Formalism.L2.Col
theorem _root_.solution (hB : BasePi ST π) (hTπ : π * cO E π = (T : 𝓞 E)) (hST : ∀ P : Pl E, P ∈ ST ↔ π ∈ P.asIdeal)
    (hcard : ∀ P ∈ ST, Nat.card (𝓞 E ⧸ P.asIdeal) = T) (hSG : ∀ v : HeightOneSpectrum (𝓞 F), (T : 𝓞 F) ∈ v.asIdeal → v ∉ plUnder F SG)
    (hidx : (baseLb E n ST).toAddSubgroup.relIndex
      (Submodule.span (𝓞 E) (Formalism.BasicNotions.dualSet (hc.sig : E →+* E) (1 : Matrix (Fin n) (Fin n) E) (baseLb E n ST))).toAddSubgroup = T ^ (2 * f))
    (lam : (Subgroup.pi Set.univ Hw : Subgroup (GLG E n SG)) →* ℂˣ)
    (hQ : QOpen q) (hQT : ∀ P : Q, (T : 𝓞 F) ∉ (qv F P.1).asIdeal) (σ₀ : K →+* ℂ)
    (κ : (stepOfQ hc n Hw q hB hTπ hST hcard hSG hidx lam hQ hQT σ₀).U) (κ' : (stepOf hc n Hw hB hTπ hST hcard hSG hidx lam).U)
    (he : κ.1 = κ'.1) (h1 : ∀ P : Q, bc (prV (E := E) (qv F P.1)) κ.1 = 1) :
    (stepOfQ hc n Hw q hB hTπ hST hcard hSG hidx lam hQ hQT σ₀).chi κ = (stepOf hc n Hw hB hTπ hST hcard hSG hidx lam).chi κ' := by
  have h2 : chiQ q _ σ₀ κ = 1 := chiQ_eq_one_of hc n Hw q σ₀ (κ : levUQ hc n ST SG Q (Subgroup.pi Set.univ Hw) q) h1
  show levTyp lam (Subgroup.inclusion (levUQ_le q _) κ) * (chiQ q _ σ₀ κ)⁻¹ = levTyp lam κ'
  rw [h2, inv_one, mul_one]
  congr 1
  exact Subtype.ext he
end Formalism.L2.Col
