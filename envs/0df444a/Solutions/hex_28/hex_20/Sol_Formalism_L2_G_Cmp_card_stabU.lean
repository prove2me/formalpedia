-- Prove2me | solution 1 for Formalism.L2.G.Cmp.card_stabU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:58:07.40407+00:00
-- url     : https://prove2.me/submissions/88da651e-b02d-4329-89f1-bb9210fa56b8

import Definitions.hex_dd.hex_01.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsGat
import Definitions.hex_3c.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsStab
import Theorems.hex_52.hex_9e.Thm_Formalism_L2_G_Cmp_clsOf_spec
import Theorems.hex_f2.hex_eb.Thm_Formalism_L2_G_Cmp_Fib_mk_eq_iff
import Theorems.hex_ee.hex_cc.Thm_Formalism_L2_G_Cmp_exists_ratA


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
theorem _root_.solution (x : GA sp) : Nat.card (StabU L x) = Nat.card (C.stab 0 (clsOf L (Fib.mkC (HA sp) (KA L) x))) := by
  obtain ⟨h, hh, κ, hκ, e⟩ := (Fib.mk_eq_iff (HA sp) (KA L) _ _).1 (clsOf_spec (L := L) (Fib.mkC (HA sp) (KA L) x))
  obtain ⟨h0, rfl⟩ := exists_ratA h hh
  exact (Nat.card_congr ((stabRec _).trans (stabConj _ x h0 κ hκ e))).symm
end Formalism.L2.G.Cmp
