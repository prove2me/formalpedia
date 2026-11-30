-- Prove2me | solution 1 for GlobalTheory.memKL_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:51:48.921359+00:00
-- url     : https://prove2.me/submissions/d147d2f6-c87f-4ac6-9518-9d0ff62033db

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_37.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfSchemeTheoreticallyDominant
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} (hL : L.IsLB) (T : Over S) :
    MemKL A L (1 : T ⟶ A) := by
  intro p
  refine ⟨⊤, trivial, ?_⟩
  have e : lift (fst T A ≫ (1 : T ⟶ A)) (snd T A) ≫ μ[A] = snd T A := by
    change (fst T A ≫ (1 : T ⟶ A)) * snd T A = snd T A
    rw [MonObj.comp_one, _root_.one_mul]
  obtain ⟨c, hc, -⟩ := exists_gen hL (φ := (PEmpty.elim : PEmpty → ((T ⊗ A).left ⟶ A.left))) (ε := PEmpty.elim)
    (φ' := (![(lift (fst T A ≫ (1 : T ⟶ A)) (snd T A) ≫ μ[A]).left, (snd T A).left] : Fin 2 → _)) (ε' := ![1, -1])
    (fun V _ h => by rw [e]; simp [Fin.prod_univ_two]) (LB.oneGen L)
    (fun i j => (map_one _).trans (Eq.symm ((congrArg₂ (· * ·) (Finset.prod_of_isEmpty _) (map_one _)).trans
      (_root_.one_mul _))))
  exact gen_chartPull (chartPullPull _ _ _ rfl) c hc
end GlobalTheory
