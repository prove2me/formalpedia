-- Prove2me | solution 1 for Formalism.L2.G.Cmp.orb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:38:08.759726+00:00
-- url     : https://prove2.me/submissions/8b8b5ff5-d1e8-475b-b89d-19001562edc4

import Definitions.hex_e9.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
import Definitions.hex_fc.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsMain
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ee.hex_cc.Thm_Formalism_L2_G_Cmp_exists_ratA
import Theorems.hex_b1.hex_d1.Thm_Formalism_L2_G_Cmp_mem_gamC_iff
import Theorems.hex_4b.hex_13.Thm_Formalism_L2_G_Cmp_ratA_mem
import Theorems.hex_3b.hex_cd.Thm_Formalism_L2_G_Cmp_tupOf_eq_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    {L : ColLevel R F E sp gp C A clsLat} {p nV n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf]
    [Algebra O Kf] {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} {m : ℕ}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (I : LocId L p nV W Qq) (hk : m + 1 = R.k) (y : GA sp) (g g' : Fin nV → GL (Fin (m + 1)) Qq) :
    (∃ γ ∈ HA sp, y⁻¹ * γ * y ∈ KA' L p ∧ g'⁻¹ * (prP I hk γ * g) ∈ stabTup (nV := nV) (k := m + 1) (Qq := Qq) W) ↔
      ∃ γ : gamC sp.cm.sig sp.gram0 (Formalism.L2.Herm.awayFrom₂ L p) (y : GL (Fin R.k) _),
        tupOf W g' = fun v => gMap W (prP I hk (ratA sp γ.1) v) (tupOf W g v) := by
  have key : ∀ γ : GA sp, g'⁻¹ * (prP I hk γ * g) ∈ stabTup (nV := nV) (k := m + 1) (Qq := Qq) W ↔
      tupOf W g' = fun v => gMap W (prP I hk γ v) (tupOf W g v) := by
    intro γ
    rw [← tupOf_eq_iff, eq_comm]
    have : tupOf W (prP I hk γ * g) = fun v => gMap W (prP I hk γ v) (tupOf W g v) := by
      funext v
      exact gMap_mul W _ _ _
    rw [this]
  constructor
  · rintro ⟨γ, hγ, h1, h2⟩
    obtain ⟨γ0, rfl⟩ := exists_ratA γ hγ
    exact ⟨⟨γ0, (mem_gamC_iff y γ0).2 h1⟩, (key _).1 h2⟩
  · rintro ⟨γ, h⟩
    exact ⟨ratA sp γ.1, ratA_mem _, (mem_gamC_iff y γ.1).1 γ.2, (key _).2 h⟩
end Formalism.L2.G.Cmp
