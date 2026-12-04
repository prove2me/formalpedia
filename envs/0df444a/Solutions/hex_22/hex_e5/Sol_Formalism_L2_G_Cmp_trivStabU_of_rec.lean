-- Prove2me | solution 1 for Formalism.L2.G.Cmp.trivStabU_of_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:10:27.173188+00:00
-- url     : https://prove2.me/submissions/3695eb71-c4af-49a7-9f90-e2eeb924a523

import Definitions.hex_dd.hex_01.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsGat
import Definitions.hex_3c.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsStab
import Theorems.hex_28.hex_20.Thm_Formalism_L2_G_Cmp_card_stabU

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
attribute [local irreducible] Formalism.L2.G.repP
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    {L : ColLevel R F E sp gp C A clsLat} {p nV n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf]
    [Algebra O Kf] {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} {m : ℕ}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (h : ∀ c : C.cls 0, Nat.card (C.stab 0 c) = 1) : TrivStabU L := by
  intro x γ hγ
  have h1 : Nat.card (StabU L x) = 1 := by rw [card_stabU, h]
  have h2 : Subsingleton (StabU L x) := (Nat.card_eq_one_iff_unique.1 h1).1
  have h3 : x⁻¹ * ratA sp (1 : UJ (sp.cm.sig : E →+* E) sp.gram0) * x ∈ KA L := by
    rw [map_one, mul_one, inv_mul_cancel]; exact (KA L).one_mem
  exact congrArg Subtype.val (h2.elim (⟨γ, hγ⟩ : StabU L x) ⟨1, h3⟩)
end Formalism.L2.G.Cmp
