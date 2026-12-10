-- Prove2me | solution 1 for Formalism.L2.Col.tam_lat_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:46:21.373528+00:00
-- url     : https://prove2.me/submissions/5f391650-da3c-47ea-9651-65bca8ab9225

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Theorems.hex_15.hex_2b.Thm_Formalism_L2_Col_tam_ratHom
import Theorems.hex_db.hex_e7.Thm_Formalism_L2_Col_Deco_L_act
import Theorems.hex_ed.hex_33.Thm_Formalism_L2_Col_Deco_Lsh_act
import Theorems.hex_39.hex_95.Thm_Formalism_L2_Col_rlc_ratHom_apply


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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
include hc
namespace Formalism.L2.Col
theorem _root_.solution (g₀ : UF E n × H) (d' d₁ : DecoSet E n ST SG) (hg₀ : g₀ • d' = d₁) :
    Formalism.L2.Forms.mulLat ((ufGL E n g₀.1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) d'.1.L = d₁.1.L ∧
      Formalism.L2.Forms.mulLat ((ufGL E n g₀.1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) d'.1.Lsh = d₁.1.Lsh ∧
      ∀ (P : ST) y, d'.1.f P y = d₁.1.f P (((ufGL E n g₀.1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ y) := by
  subst hg₀
  have hap : ∀ y, ((ufGL E n g₀.1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ y = ((g₀.1 : UF E n) : Sp E n ≃ₗ[E] Sp E n) y := by
    intro y
    have h1 := rlc_ratHom_apply hc n ⟨ufGL E n g₀.1, tam_ufGL_mem hc n g₀.1⟩ y
    rw [tam_ratHom] at h1
    exact h1.symm
  have hm : ∀ L : Submodule (𝓞 E) (Sp E n), Formalism.L2.Forms.mulLat ((ufGL E n g₀.1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) L =
      gmap ((g₀.1 : UF E n) : Sp E n ≃ₗ[E] Sp E n) L := by
    intro L
    unfold Formalism.L2.Forms.mulLat gmap
    congr 1
    apply LinearMap.ext
    intro y
    exact hap y
  refine ⟨by rw [hm, rlc_smul_val, Deco.L_act], by rw [hm, rlc_smul_val, Deco.Lsh_act _ g₀.1.2], fun P y => ?_⟩
  show d'.1.f P y = d'.1.f P (((g₀.1 : UF E n) : Sp E n ≃ₗ[E] Sp E n).symm (((ufGL E n g₀.1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ y))
  rw [hap, LinearEquiv.symm_apply_apply]
end Formalism.L2.Col
