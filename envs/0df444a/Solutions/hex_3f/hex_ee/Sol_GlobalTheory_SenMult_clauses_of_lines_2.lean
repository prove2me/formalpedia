-- Prove2me | solution 2 for GlobalTheory.SenMult.clauses_of_lines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:13:04.750789+00:00
-- url     : https://prove2.me/submissions/0eb087b0-32ec-43dc-9e1c-6b936e303e63

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_c7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramified
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanImageEqCard
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Definitions.hex_f6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfDiag
import Theorems.hex_8e.hex_fe.Thm_GlobalTheory_SenMult_quot_clauses
import Theorems.hex_75.hex_74.Thm_GlobalTheory_SenMult_diag_quot
import Theorems.hex_d2.hex_c0.Thm_P2M_GlobalTheory_SenMult_EN__eq_08056027cad5
import Theorems.hex_06.hex_00.Thm_P2M_GlobalTheory_SenMult_EkN__eq_9f91d1bb5984
import Theorems.hex_04.hex_5f.Thm_GlobalTheory_SenMult_count_pairs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_10.hex_21.Thm_GlobalTheory_SenLines_Coords_exists_coords
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.PFlat.div_self



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenMult
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines TensorProduct
open GlobalTheory.WachTie.MatF
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (J : O⟦X⟧ →ₐ[O] O⟦X⟧) (i : ZMod n)
open Formalism.MainNotions
namespace GlobalTheory.SenMult
theorem _root_.solution [CharZero LL] [IsDomain O] [IsPrincipalIdealRing O] [IsFractionRing O LL]
    (hJ : QFrame W W.gam J) {r : ℕ} (b : Module.Basis (Fin r) (LetA O n) ↥(W.N T))
    (hb : ∀ k, (b k : W.DD T) ∈ W.NΔ T) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p)
    (hχ' : ∀ k : ℤ, k ≠ 0 → algebraMap O LL (W.χΓ W.gam : O) ^ k ≠ 1)
    (hρ : ∀ f, W.lev i ζ (W.γA W.gam f) = rescale (algebraMap O LL (W.χΓ W.gam : O)) (W.lev i ζ f))
    (hγ : ∀ (x : ↥(W.N T)) hx (k : ℤ), W.levN T i ζ ⟨W.γD T W.gam x, hx⟩ k =
      algebraMap O LL (W.χΓ W.gam : O) ^ k • W.levN T i ζ x k)
    (u : Fin r → ℤ) (d : Fin r → T.V ⊗[Qp] BdR) (hd : LinearIndependent LL d)
    (hL : SpanIsLines (W.levN T i ζ) u d LL) (y k : ℕ) :
    Module.Free O (↥(tableLineDegreeTwo.ENΔ W T i y) ⧸ (tableLineDegreeTwo.EkNΔ W T i k).comap (tableLineDegreeTwo.ENΔ W T i y).subtype) ∧
      Module.Finite O (↥(tableLineDegreeTwo.ENΔ W T i y) ⧸ (tableLineDegreeTwo.EkNΔ W T i k).comap (tableLineDegreeTwo.ENΔ W T i y).subtype) ∧
      (∃ F : Finset ℤ, ∀ m ∈ tableLineDegreeTwo.ENΔ W T i y, Polynomial.aeval (W.γ T) (∏ x ∈ F,
        (Polynomial.X - Polynomial.C ((((DeltaInvariantLattices.uU W) ^ (-x) : Oˣ)) : O))) m ∈ tableLineDegreeTwo.EkNΔ W T i k) ∧
      ∀ x : ℤ, (Module.finrank O (↥(tableLineDegreeTwo.SenEig W T i y k x) ⧸
          (tableLineDegreeTwo.EkNΔ W T i k).comap (tableLineDegreeTwo.SenEig W T i y k x).subtype) : ℤ) =
        ∑ j ∈ Finset.Icc (1 - (k : ℤ)) (y : ℤ), ((Finset.univ.filter fun s => x - j = u s).card : ℤ) := by
  classical
  have hinj := IsFractionRing.injective O LL
  have hχ : algebraMap O LL (W.χΓ W.gam : O) ≠ 0 := ((W.χΓ W.gam).isUnit.map _).ne_zero
  have hu : ∀ a : ℤ, algebraMap O LL ((DeltaInvariantLattices.uU W ^ a : Oˣ) : O) = algebraMap O LL (W.χΓ W.gam : O) ^ a := fun a => by
    have := map_zpow (Units.map (algebraMap O LL).toMonoidHom) (DeltaInvariantLattices.uU W) a
    have h2 := congrArg Units.val this
    rw [Units.val_zpow_eq_zpow_val] at h2
    exact h2
  obtain ⟨e, h1, h2, h3⟩ := GlobalTheory.SenLines.Coords.exists_coords (W.lev i ζ) (W.levN T i ζ) u d hd
    (fun a x => funext fun k => W.levN_smul T i ζ a x k) hL
  obtain ⟨hfr, hfi, hP, hs, hdiag⟩ := diag_quot W T J i hinj hJ b hb ζ hζ _ hχ
    (fun k hk => by rw [← zpow_natCast]; exact hχ' k (by omega)) hρ u e h1 h2
    (fun x hx k => h3 _ x _ hχ (hγ x hx) k) (-(y : ℤ)) k (by omega)
  obtain ⟨c1, c2⟩ := quot_clauses (F := LL) _ _ _ hP hs _ hdiag
  unfold tableLineDegreeTwo.SenEig
  rw [ENΔ_eq W T J i hJ, EkNΔ_eq W T J i hJ]
  refine ⟨hfr, hfi, ⟨Finset.univ.image fun p : Fin r × Fin ((k : ℤ) - -(y : ℤ)).toNat =>
    -(-(y : ℤ) - u p.1 + (p.2 : ℕ)), c1 _ fun s hs => ?_⟩, fun x => ?_⟩
  · obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hs
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ p)) ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hu, neg_neg, sub_self]
  · rw [← count_pairs]
    congr 1
    refine (c2 _).trans ?_
    rw [Multiset.count_map, hu]
    change (Finset.univ.filter _).card = _
    congr 1
    refine Finset.filter_congr fun p _ => ⟨fun h => ?_, fun h => by rw [h]⟩
    by_contra hne
    exact hχ' _ (sub_ne_zero.2 hne) (by rw [zpow_sub₀ hχ, h, div_self (zpow_ne_zero _ hχ)])
end GlobalTheory.SenMult
