-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents.carriesCusp_formsLOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:07:06.254229+00:00
-- url     : https://prove2.me/submissions/e365a07e-781e-4274-abf2-2f6d7c7267b6

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_d5.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_BaseEmbeddingInclusion
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith
open scoped TensorProduct
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents
theorem _root_.solution (T : Core D) (j : ℕ) (w : WeightFamilies.Wt D j)
    {LL : Type} [Field LL] [NumberField LL] [Algebra T.Q.c.F LL]
    {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    (Comp : (LL →+* ℂ) → Type) (X : ∀ σ, Comp σ → ReciprocityTheory.ChartRestriction.G.FD.Data E r)
    (la : ∀ σ c, ReciprocityTheory.ChartRestriction.G.FD.Wt (X σ c).Ψ r)
    (rd : ∀ σ : LL →+* ℂ, Cusp T j w →ₛₗ[σ.comp (algebraMap T.Q.c.F LL)] FDSec (X σ))
    (V : (LL →+* ℂ) → _) (dict) (mu) (hL2) (hRd) (h0) (hz) (ha) (hs)
    {G : Type} [Group G] (ρC : G →* (Cusp T j w →ₗ[T.Q.c.F] Cusp T j w)) (chiC : G →* (T.Q.c.F)ˣ) :
    CarriesCusp T j w
      (formsLOf (D := D) Comp X la rd V dict mu hL2 hRd (T.PtM j) (fun lp y f => T.nrmM j lp y (f : T.R j))
        h0 hz ha hs ρC chiC) incl := by
  refine ⟨TensorProduct.isBaseChange _ _ LL, rfl, fun lp f h => ?_⟩
  have e : (LinearEquiv.ofInjective (incl (K := T.Q.c.F) (L := LL) (M := Cusp T j w)) incl_injective).symm
      ⟨incl f, h⟩ = f := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  refine forall_congr' fun y => ?_
  show T.nrmM j lp y (((LinearEquiv.ofInjective (incl (K := T.Q.c.F) (L := LL) (M := Cusp T j w))
    incl_injective).symm ⟨incl f, h⟩ : Cusp T j w) : T.R j) ≤ 1 ↔ _
  rw [e]
end GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents
