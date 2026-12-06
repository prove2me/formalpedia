-- Prove2me | solution 1 for GlobalTheory.T.exists_global_coordinates_rational_flagPair
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:24:07.502837+00:00
-- url     : https://prove2.me/submissions/da86ad1e-5818-4917-b3d2-e3c9365d6438

import Mathlib
import Definitions.hex_08.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalCoordinatesRationalFlagPair
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_5c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalCoordinatesRationalFlagPairStatement
import Theorems.hex_ec.hex_02.Thm_Formalism_L2_SG_Pf_Cnt_R1_dual_of_flag
import Theorems.hex_9c.hex_60.Thm_GlobalTheory_HL_GCoordEx_cval_E
import Theorems.hex_3e.hex_d7.Thm_GlobalTheory_HL_GCoordEx_cval_ne
import Theorems.hex_ee.hex_4a.Thm_GlobalTheory_HL_GCoordEx_eL_bcP
import Theorems.hex_2f.hex_48.Thm_GlobalTheory_HL_GCoordEx_frFac_mul
import Theorems.hex_12.hex_fc.Thm_GlobalTheory_HL_GCoordEx_gram_bL
import Theorems.hex_d6.hex_b5.Thm_GlobalTheory_HL_GCoordEx_h_eqG
import Theorems.hex_94.hex_0e.Thm_GlobalTheory_HL_GCoordEx_iF_unit
import Theorems.hex_0a.hex_16.Thm_GlobalTheory_HL_GCoordEx_isUnit_unitAt
import Theorems.hex_50.hex_8d.Thm_GlobalTheory_HL_GCoordEx_loc_dual
import Theorems.hex_fe.hex_94.Thm_GlobalTheory_HL_GCoordEx_loc_ex
import Theorems.hex_b6.hex_92.Thm_GlobalTheory_HL_GCoordEx_loc_iso
import Theorems.hex_56.hex_a3.Thm_GlobalTheory_HL_GCoordEx_memF_of
import Theorems.hex_06.hex_05.Thm_GlobalTheory_HL_GCoordEx_split_fin
import Theorems.hex_bf.hex_70.Thm_GlobalTheory_HL_GCoordEx_split_isSome
import Theorems.hex_f8.hex_b9.Thm_GlobalTheory_HL_GCoordEx_unit_of_mem
import Theorems.hex_95.hex_30.Thm_GlobalTheory_LocDiffGen_diff_sub
import Theorems.hex_b9.hex_84.Thm_GlobalTheory_LocDiffGen_dual_sub
import Theorems.hex_67.hex_72.Thm_GlobalTheory_LocDiffGen_iF_int
import Theorems.hex_b2.hex_83.Thm_PI_CntNotIntW_algMap_mem_O
import Theorems.hex_5c.hex_75.Thm_trace_dual_local
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
namespace GlobalTheory.LocDiffGen
variable {D : D7}
theorem dual_glob (Z : LocDat D) (p : PlF D) (t : D.host.F)
    (ht : ∀ a : 𝓞 D.host.F, ∃ n : ℤ, Algebra.trace ℚ D.host.F (t * a) = n) :
    Z.δ p * (D.s.atP p).ιF t ∈ 𝒪[(D.s.atP p).Fp] := by
  haveI : Fact (Loc.resChar p).Prime := (D.s.atP p).ellPrime
  haveI := (D.s.atP p).lf
  exact dual_sub Z p _ (fun c hc => trace_dual_local D.host.F p (D.s.atP p).Fp (D.s.atP p).qlCont
    (D.s.atP p).qlFin (D.s.atP p).ιF (D.s.atP p).dense (D.s.atP p).val t ht c hc)
end GlobalTheory.LocDiffGen
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
namespace GlobalTheory.LocDiffGen
variable {D : D7}
theorem span_different_eq : ∀ (D : D7) (Z : LocDat D) (p : PlF D), Submodule.span (Z.M p).L.O ((fun x : 𝓞 D.host.F => (D.s.atP p).ιE (algebraMap D.host.F D.host.E x)) '' (differentIdeal ℤ (𝓞 D.host.F) : Set (𝓞 D.host.F))) = Submodule.span (Z.M p).L.O {algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p)} := by
  intro D Z p
  obtain ⟨-, hδ, -, hO, -, -⟩ := Z.agree p
  have hmem : ∀ c ∈ 𝒪[(D.s.atP p).Fp], algebraMap (D.s.atP p).Fp (D.s.atP p).Ep c ∈ (Z.M p).L.O := by
    intro c hc; rw [hO]; exact PI.CntNotIntW.algMap_mem_O D p c hc
  have hf : ∀ x : 𝓞 D.host.F, (D.s.atP p).ιE (algebraMap D.host.F D.host.E x) =
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((D.s.atP p).ιF (x : D.host.F)) :=
    fun x => (D.s.atP p).compat _
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨⟨_, hmem _ (diff_sub Z p x hx)⟩, ?_⟩
    show algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((Z.δ p)⁻¹ * (D.s.atP p).ιF (x : D.host.F)) *
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p) = _
    rw [← map_mul]
    show _ = (D.s.atP p).ιE (algebraMap D.host.F D.host.E (x : D.host.F))
    rw [hf]
    congr 1
    field_simp
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    set N := Submodule.span (Z.M p).L.O ((fun x : 𝓞 D.host.F => (D.s.atP p).ιE (algebraMap D.host.F D.host.E x)) '' (differentIdeal ℤ (𝓞 D.host.F) : Set (𝓞 D.host.F))) with hN
    have h10 : (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F) ≠ 0 := one_ne_zero
    have hIJ : ((differentIdeal ℤ (𝓞 D.host.F) : Ideal (𝓞 D.host.F)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F) *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F) = 1 := by
      rw [coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := D.host.F) (B := 𝓞 D.host.F)]
      exact inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ h10)
    have key : ∀ y : D.host.F, y ∈ (((differentIdeal ℤ (𝓞 D.host.F) : Ideal (𝓞 D.host.F)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F) *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F)) →
        algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p * (D.s.atP p).ιF y) ∈ N := by
      intro y hy
      rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul] at hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro m hm n hn
        obtain ⟨x, hx, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hm
        have hn' := (FractionalIdeal.mem_dual h10).1 hn
        have ht : ∀ a : 𝓞 D.host.F, ∃ k : ℤ, Algebra.trace ℚ D.host.F (n * a) = k := by
          intro a
          obtain ⟨k, hk⟩ := hn' _ ((FractionalIdeal.mem_one_iff _).2 ⟨a, rfl⟩)
          exact ⟨k, by rw [← Algebra.traceForm_apply, ← hk]; simp⟩
        have hc := dual_glob Z p n ht
        have e : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p * (D.s.atP p).ιF (algebraMap (𝓞 D.host.F) D.host.F x * n)) =
            (⟨_, hmem _ hc⟩ : (Z.M p).L.O) • (D.s.atP p).ιE (algebraMap D.host.F D.host.E (x : D.host.F)) := by
          rw [hf, Subring.smul_def]
          show _ = algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p * (D.s.atP p).ιF n) * _
          rw [← map_mul, map_mul (D.s.atP p).ιF]
          congr 1
          show _ = _ * (D.s.atP p).ιF (algebraMap (𝓞 D.host.F) D.host.F x)
          ring
        rw [e]
        exact N.smul_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      · intro a b ha hb
        rw [map_add, mul_add, map_add]
        exact N.add_mem ha hb
    have h1 := key 1 (by rw [hIJ]; exact (FractionalIdeal.mem_one_iff _).2 ⟨1, map_one _⟩)
    have e1 : Z.δ p * (D.s.atP p).ιF 1 = Z.δ p := by rw [map_one, mul_one]
    rw [e1] at h1
    exact h1
end GlobalTheory.LocDiffGen
end
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HL.GCoordEx
open ValuativeRel
section Fin
variable {D : D7}
theorem delta_unit (D : D7) (Z : LocDat D) :
    {p : PlF D | ¬ ∃ u : (𝒪[(D.s.atP p).Fp])ˣ, ((u : 𝒪[(D.s.atP p).Fp]) : (D.s.atP p).Fp) = Z.δ p}.Finite := by
  refine (Ideal.finite_factors (I := differentIdeal ℤ (𝓞 D.host.F)) ?_).subset ?_
  · exact differentIdeal_ne_bot
  intro p hp
  simp only [Set.mem_setOf_eq] at hp ⊢
  rw [Ideal.dvd_iff_le]
  intro x hx
  by_contra hxp
  apply hp
  obtain ⟨-, hδ, -, hO, -, -⟩ := Z.agree p
  have hspan := GlobalTheory.LocDiffGen.span_different_eq D Z p
  have himg : ∀ y : 𝓞 D.host.F, (D.s.atP p).ιE (algebraMap D.host.F D.host.E (y : D.host.F)) =
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((D.s.atP p).ιF (y : D.host.F)) := fun y => (D.s.atP p).compat _
  have hin : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p) ∈ (D.s.atP p).O := by
    have hm : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p) ∈ Submodule.span (Z.M p).L.O
        ((fun x : 𝓞 D.host.F => (D.s.atP p).ιE (algebraMap D.host.F D.host.E x)) ''
          (differentIdeal ℤ (𝓞 D.host.F) : Set (𝓞 D.host.F))) := by
      rw [hspan]; exact Submodule.mem_span_singleton_self _
    have key : ∀ v ∈ Submodule.span (Z.M p).L.O
        ((fun x : 𝓞 D.host.F => (D.s.atP p).ιE (algebraMap D.host.F D.host.E x)) ''
          (differentIdeal ℤ (𝓞 D.host.F) : Set (𝓞 D.host.F))), v ∈ (Z.M p).L.O := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨y, -, rfl⟩ := hz
        show (D.s.atP p).ιE (algebraMap D.host.F D.host.E (y : D.host.F)) ∈ (Z.M p).L.O
        rw [himg, hO]
        exact PI.CntNotIntW.algMap_mem_O D p _ (GlobalTheory.LocDiffGen.iF_int p y)
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | smul c a _ ha => exact (Z.M p).L.O.mul_mem c.2 ha
    rw [← hO]
    exact key _ hm
  have hx2 : (D.s.atP p).ιE (algebraMap D.host.F D.host.E (x : D.host.F)) ∈
      (Z.M p).L.O ∙ algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p) := by
    rw [← hspan]
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  obtain ⟨o, ho⟩ := Submodule.mem_span_singleton.1 hx2
  obtain ⟨hinvx, hx0⟩ := iF_unit p x hxp
  rw [himg] at ho
  have hinv : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p)⁻¹ ∈ (D.s.atP p).O := by
    have e : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p)⁻¹ =
        (o : (D.s.atP p).Ep) * algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((D.s.atP p).ιF (x : D.host.F))⁻¹ := by
      have ho' : (o : (D.s.atP p).Ep) * algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p) =
          algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((D.s.atP p).ιF (x : D.host.F)) := ho
      have h3 : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p)⁻¹ =
          algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((D.s.atP p).ιF (x : D.host.F)) *
            algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (((D.s.atP p).ιF (x : D.host.F))⁻¹ * (Z.δ p)⁻¹) := by
        rw [← map_mul]; congr 1; field_simp
      rw [h3, ← ho', map_mul]
      have h4 : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p) * algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hδ, map_one]
      calc (o : (D.s.atP p).Ep) * algebraMap _ _ (Z.δ p) *
            (algebraMap _ _ ((D.s.atP p).ιF (x : D.host.F))⁻¹ * algebraMap _ _ (Z.δ p)⁻¹)
          = (o : (D.s.atP p).Ep) * algebraMap _ _ ((D.s.atP p).ιF (x : D.host.F))⁻¹ *
            (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p) * algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p)⁻¹) := by ring
        _ = _ := by rw [h4, mul_one]
    rw [e, ← hO]
    refine (Z.M p).L.O.mul_mem o.2 ?_
    rw [hO]
    exact PI.CntNotIntW.algMap_mem_O D p _ hinvx
  exact unit_of_mem hδ (memF_of p _ hin) (memF_of p _ hinv)
end Fin
end GlobalTheory.HL.GCoordEx
end
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HL.GCoordEx
open ValuativeRel
section Main
variable {D : D7}
theorem cval_unit_fin (Z : LocDat D) :
    {p : PlF D | ¬ ∃ u : (𝒪[(D.s.atP p).Fp])ˣ, ((u : 𝒪[(D.s.atP p).Fp]) : (D.s.atP p).Fp) = cval Z p}.Finite := by
  refine ((delta_unit D Z).union (isUnit_unitAt D)).subset ?_
  intro p hp
  simp only [Set.mem_setOf_eq, Set.mem_union] at hp ⊢
  by_contra h
  push_neg at h
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  refine hp ⟨u * v, ?_⟩
  rw [cval, ← hu, ← hv, Units.val_mul, MulMemClass.coe_mul]
end Main
end GlobalTheory.HL.GCoordEx
end
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HL.GCoordEx
open ValuativeRel
section Main
variable {D : D7}
theorem exists_gen (D : D7) (Z : LocDat D) (N N' : ℕ) (hN : 0 < N) (hN' : 0 < N')
    (F00 : LFlag (VS D) D.R.rS (N : D.host.E)) (F'0 : LFlag (VS D) D.R.rS (N' : D.host.E))
    (FP : ∀ p : PlF D, Formalism.MainNotions.S.LocNG.FPair (locH Z p) D.R.rS)
    (hFP : ∀ p, AtBase Z p F00 F'0 N N' (FP p) ∧ (FP p).RelG (Formalism.MainNotions.S.LocNG.theta (Z.M p))) :
    ∃ G : GFrames (placesOf Z) D.R.rS D.R.k, Nonempty (GCoord Z F00 F'0 FP G) := by
  obtain ⟨y, hy⟩ := Formalism.L2.SG.Pf.Cnt.R1.dual_of_flag D hN F00.fl
  obtain ⟨y', hy'⟩ := Formalism.L2.SG.Pf.Cnt.R1.dual_of_flag D hN' F'0.fl
  have hloc : ∀ p, ∃ S : Frames (Z.M p).L D.R.rS D.R.k,
      S.Hm = Matrix.of (fun i j => (locH Z p).h (bL D p i) (bL D p j)) ∧
      S.es = (fun j : Fin D.R.rS => (bL D p).equivFun
        (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (cval Z p ^ (D.R.rS - (j : ℕ))) • baseChange₂ D p (y j))) ∧
      S.es' = (fun j : Fin D.R.rS => (bL D p).equivFun
        (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (cval Z p ^ (D.R.rS - (j : ℕ))) • baseChange₂ D p (y' j))) ∧
      S.gg = (Z.M p).split.isSome ∧ ∃ c : WCoord (FP p) S, c.e = (bL D p).equivFun := by
    intro p
    obtain ⟨⟨hA, hB, -, -⟩, hR⟩ := hFP p
    refine loc_ex (Z.agree p).1 (locH Z p) D.R.rS D.R.k (FP p) hR (bL D p) _ _ ?_ ?_ ?_ ?_
    · intro a j; rw [hA]; exact loc_dual Z p F00.fl y hy a j
    · intro a j; rw [hB]; exact loc_dual Z p F'0.fl y' hy' a j
    · intro i j; exact loc_iso Z p _ _ F00.fl y hy i j
    · intro i j; exact loc_iso Z p _ _ F'0.fl y' hy' i j
  choose S hS using hloc
  choose W hW using fun p => (hS p).2.2.2.2
  have heq : ∀ p, (bL D p).equivFun = eL D p := fun p => Module.Basis.equivFun_ofEquivFun _
  refine ⟨
    { Hm := HmG D
      f := fun a => eG D (frame F00 a)
      f' := fun a => eG D (frame F'0 a)
      es := fun a => eG D (y a)
      es' := fun a => eG D (y' a)
      c := fun p => Units.mk0 (cval Z p) (cval_ne Z p)
      S := S
      Hm_eq := fun p => by rw [(hS p).1, gram_bL]; rfl
      f_eq := ?_
      f'_eq := ?_
      es_eq := ?_
      es'_eq := ?_
      c_unit := ?_
      gg_fin := ?_ }, ⟨
    { e := eG D
      h_eq := h_eqG
      f_eq := fun a => rfl
      f'_eq := fun a => rfl
      c := W
      compat := ?_
      c_eq := ?_ }⟩⟩
  · intro p a
    obtain ⟨⟨hA, -, -, -⟩, -⟩ := hFP p
    rw [(W p).f_eq, hW p, hA, heq, ← eL_bcP Z]
    show algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (cval Z p ^ (D.R.rS - (a : ℕ))) •
      eL D p (frFac Z.δ p a • baseChange₂ D p (frame F00 a)) = eL D p (baseChange₂ D p (frame F00 a))
    rw [LinearEquiv.map_smul, smul_smul, frFac_mul, one_smul]
  · intro p a
    obtain ⟨⟨-, hB, -, -⟩, -⟩ := hFP p
    rw [(W p).f'_eq, hW p, hB, heq, ← eL_bcP Z]
    show algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (cval Z p ^ (D.R.rS - (a : ℕ))) •
      eL D p (frFac Z.δ p a • baseChange₂ D p (frame F'0 a)) = eL D p (baseChange₂ D p (frame F'0 a))
    rw [LinearEquiv.map_smul, smul_smul, frFac_mul, one_smul]
  · intro p a
    rw [(hS p).2.1]
    show (bL D p).equivFun _ = _
    rw [heq, LinearEquiv.map_smul, eL_bcP Z]
    rfl
  · intro p a
    rw [(hS p).2.2.1]
    show (bL D p).equivFun _ = _
    rw [heq, LinearEquiv.map_smul, eL_bcP Z]
    rfl
  · exact cval_unit_fin Z
  · refine (split_fin D).subset ?_
    intro p hp
    simp only [Set.mem_setOf_eq] at hp ⊢
    rw [← split_isSome Z p, ← (hS p).2.2.2.1]
    exact hp
  · intro p x
    have h1 := congrArg (fun e : Vp D p ≃ₗ[(D.s.atP p).Ep] (Fin (D.R.k + 2 * D.R.rS + 1) → (D.s.atP p).Ep) =>
      e (baseChange₂ D p x)) ((hW p).trans (heq p))
    exact h1.trans (eL_bcP Z p x)
  · intro p
    show algebraMap _ _ (cval Z p) = _
    rw [cval_E]
end Main
end GlobalTheory.HL.GCoordEx
end
end
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HL.GCoordEx
open ValuativeRel
section Main
variable {D : D7}
theorem exists_global_coords : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), Formalism.MainNotions.S.Cnt.Stand D u u' → ∀ (w : Point D.host.E (D.R.rS + 1)) (F00 : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F'0 : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (FP : ∀ p : PlF D, LocNG.FPair (locH (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) p) D.R.rS), ZhatOM (ZhatL F00 F'0) = ptMat w → Gval F00 F'0 ≠ 0 → (∀ p, AtBase (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) p F00 F'0 (Tu D u) (Tu D u') (FP p) ∧ (FP p).RelG (LocNG.theta (Y.M p))) → ∃ G : GFrames (placesOf (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D)) D.R.rS D.R.k, Nonempty (GCoord (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) F00 F'0 FP G) := by
  intro D X Y u u' hst w F00 F'0 FP _ _ hFP
  have hN : 0 < Tu D u := by have := hst.2.2.2.1; omega
  have hN' : 0 < Tu D u' := by have := hst.2.2.2.2.1; omega
  exact exists_gen D _ _ _ hN hN' F00 F'0 FP hFP
end Main
end GlobalTheory.HL.GCoordEx
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), Formalism.MainNotions.S.Cnt.Stand D u u' → ∀ (w : Point D.host.E (D.R.rS + 1)) (F00 : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F'0 : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (FP : ∀ p : PlF D, LocNG.FPair (locH (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) p) D.R.rS), ZhatOM (ZhatL F00 F'0) = ptMat w → Gval F00 F'0 ≠ 0 → (∀ p, AtBase (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) p F00 F'0 (Tu D u) (Tu D u') (FP p) ∧ (FP p).RelG (LocNG.theta (Y.M p))) → ∃ G : GFrames (placesOf (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D)) D.R.rS D.R.k, Nonempty (GCoord (⟨Y.δ, Y.M, Y.agree⟩ : LocDat D) F00 F'0 FP G) := by
  first | exact @GlobalTheory.HL.GCoordEx.exists_global_coords | exact GlobalTheory.HL.GCoordEx.exists_global_coords | (intros; apply GlobalTheory.HL.GCoordEx.exists_global_coords <;> assumption)
