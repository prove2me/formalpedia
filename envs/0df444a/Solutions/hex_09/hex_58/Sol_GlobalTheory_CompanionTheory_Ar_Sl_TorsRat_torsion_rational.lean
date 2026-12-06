-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsRat.torsion_rational
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:35:49.086767+00:00
-- url     : https://prove2.me/submissions/d58aa605-fc73-4605-bd8d-4f462e1f5929

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_ba.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaFunctionArchimedeanFrameStatement
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_9b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnramifiedExtTorsionPointsGoodReduction
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_20.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFullTorsionNumberField
import Theorems.hex_62.hex_d5.Thm_GlobalTheory_AbTorsionAnyBase_isFinite_and_flat_torsion
import Theorems.hex_6a.hex_bc.Thm_GlobalTheory_AbelianDim_exists_relDim_of_connected
import Theorems.hex_d5.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsRat_card_points
import Theorems.hex_c4.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsRat_dim_eq
import Theorems.hex_36.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsRat_finite_split
import Theorems.hex_3f.hex_eb.Thm_GlobalTheory_exists_mulEquiv_of_isGrpPullback
import Theorems.hex_43.hex_bd.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sl_TorsRat_spMap_comp__1c297755c595
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TorsRat
variable {L : Type} [Field L]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [NumberField L]
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L]
    [NumberField L] (D : PPData H L) (m : ℕ), 1 ≤ m →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K)
      (x : Fin (m ^ (2 * D.g)) → (Over.mk (spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L))) ⟶ D.t.G)),
      (∀ i, x i ^ m = 1) ∧ ∀ (F : Type) [Field F] (f : K →+* F) (b : Sp F ⟶ Sp (𝓞 L)) (y : Over.mk b ⟶ D.t.G),
        b = spMap f ≫ spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L)) → y ^ m = 1 →
        ∃! i, y.left = spMap f ≫ (x i).left := by
  intro E _ _ _ H L _ _ D m hm
  have hA : IsAbelianScheme D.tK.G :=
    ⟨D.tK.semi.comm, D.tK.semi.smooth, D.princ.1, D.tK.semi.geomConnected⟩
  obtain ⟨g, hg⟩ := GlobalTheory.AbelianDim.exists_relDim_of_connected D.tK.G hA
  obtain rfl : g = D.g := dim_eq D hA hg
  obtain ⟨hfin, -⟩ := GlobalTheory.AbTorsionAnyBase.isFinite_and_flat_torsion _ D.tK.G hA m hm
  have hc : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (io : L →+* Ω),
      Nat.card (Over.mk (spMap io) ⟶ torsion D.tK.G m) = m ^ (2 * D.g) := by
    intro Ω _ _ io
    have : CharZero Ω := charZero_of_injective_ringHom io.injective
    rw [Nat.card_congr (GlobalTheory.TorsionUnram.torsionEquiv _ m _)]
    exact card_points _ hA hg _ m (Nat.cast_ne_zero.2 (by omega))
  obtain ⟨K, _, hK, _, x, hu⟩ := finite_split _ hfin _ (pow_ne_zero _ (by omega)) hc
  obtain ⟨e, he⟩ := GlobalTheory.exists_mulEquiv_of_isGrpPullback D.m.cart (spMap (algebraMap L K))
    (spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L))) (spMap_comp' _ _)
  have hτ : ∀ (Y : Over (Sp L)) (p : Y ⟶ torsion D.tK.G m),
      ((GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m Y p).1).left = p.left ≫ (torsion.ι D.tK.G m).left := fun _ _ => rfl
  refine ⟨K, inferInstance, hK, inferInstance,
    fun i => e (GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _ (x i)).1, fun i => ?_, ?_⟩
  · rw [← map_pow, (GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _ (x i)).2, map_one]
  intro F _ f b y hb hy
  subst hb
  have hb' : spMap f ≫ spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L)) =
      spMap (f.comp (algebraMap L K)) ≫ spMap (algebraMap (𝓞 L) L) := by
    rw [spMap_comp', spMap_comp', Category.assoc]
  obtain ⟨e', he'⟩ := GlobalTheory.exists_mulEquiv_of_isGrpPullback D.m.cart (spMap (f.comp (algebraMap L K))) _ hb'
  have hy₀ : (e'.symm y) ^ m = 1 := by rw [← map_pow, hy, map_one]
  have hyl : (e'.symm y).left ≫ D.m.cm.F = y.left := by
    rw [← he', MulEquiv.apply_symm_apply]
  obtain ⟨w, hw⟩ := (GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _).surjective ⟨e'.symm y, hy₀⟩
  have hwl : w.left ≫ (torsion.ι D.tK.G m).left = (e'.symm y).left := by
    rw [← hτ, hw]
  have key : ∀ i, y.left = spMap f ≫ (e (GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _ (x i)).1).left ↔
      w.left = spMap f ≫ (x i).left := by
    intro i
    have h1 : (e (GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _ (x i)).1).left =
        (x i).left ≫ (torsion.ι D.tK.G m).left ≫ D.m.cm.F := by
      rw [he, hτ, Category.assoc]
    rw [h1]
    constructor
    · intro h
      have hz : (spMap f ≫ (x i).left) ≫ (torsion D.tK.G m).hom = spMap (f.comp (algebraMap L K)) := by
        have := Over.w (x i)
        rw [Category.assoc, spMap_comp']
        exact congrArg (spMap f ≫ ·) this
      let w' : Over.mk (spMap (f.comp (algebraMap L K))) ⟶ torsion D.tK.G m := Over.homMk _ hz
      have h2 : GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _ w' = ⟨e'.symm y, hy₀⟩ := by
        refine Subtype.ext (Over.OverMorphism.ext (D.m.cart.1.hom_ext ?_ ?_))
        · show ((GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _ w').1).left ≫ _ = _
          rw [hτ, hyl, h]
          simp [w']
        · exact (Over.w _).trans (Over.w _).symm
      have h3 : w' = w := (GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _).injective (h2.trans hw.symm)
      rw [← h3]
      rfl
    · intro h
      rw [← hyl, ← hwl, h]
      simp
  obtain ⟨i, hi, hi'⟩ := hu F f w
  exact ⟨i, (key i).2 hi, fun j hj => hi' j ((key j).1 hj)⟩
