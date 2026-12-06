-- Prove2me | solution 1 for GlobalTheory.T.generic_local_terms_selfDual_lattices
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:02:53.434791+00:00
-- url     : https://prove2.me/submissions/60309c4f-ab33-4107-880d-82434741e048

import Mathlib
import Definitions.hex_48.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericLocalTermsSelfDualLattices
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_f7.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericLocalTermsSelfDualLatticesStatement
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_d9.hex_05.Thm_GlobalTheory_HL_CoordExist_exists_coord
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_HL_CoordInnerFst_transport
import Theorems.hex_11.hex_86.Thm_GlobalTheory_HL_CoordInnerSnd_transport
import Theorems.hex_7a.hex_59.Thm_GlobalTheory_HL_CoordTerm_grp_e
import Theorems.hex_fc.hex_39.Thm_GlobalTheory_HL_CoordTerm_inTh_iff
import Theorems.hex_12.hex_17.Thm_GlobalTheory_HL_CoordTerm_isTermW_iff
import Theorems.hex_7f.hex_2c.Thm_GlobalTheory_HL_CoordTerm_mem_lat
import Theorems.hex_f4.hex_e5.Thm_GlobalTheory_HL_CoordTerm_mem_smulLat
import Theorems.hex_80.hex_ea.Thm_GlobalTheory_HL_CoordTermWt_fam_mem
import Theorems.hex_f8.hex_56.Thm_GlobalTheory_HL_CoordTermWt_lat_span
import Theorems.hex_48.hex_d0.Thm_GlobalTheory_HL_CoordTermWt_terms_correspond
import Theorems.hex_07.hex_a2.Thm_GlobalTheory_HL_CoordTermWt_th_ne
import Theorems.hex_2a.hex_4e.Thm_GlobalTheory_HL_CoordUnip_grp_apply
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_HL_CoordUnip_transport
import Theorems.hex_a4.hex_39.Thm_GlobalTheory_HL_FrameLift_lift
import Theorems.hex_5b.hex_0e.Thm_GlobalTheory_HL_FrameOnto_exists_matrix
import Theorems.hex_53.hex_0b.Thm_GlobalTheory_HL_GenericTerm_isSD_lat
import Theorems.hex_fb.hex_38.Thm_GlobalTheory_HL_GenericTerm_mem_span_of_Mof
import Theorems.hex_b7.hex_76.Thm_GlobalTheory_HL_GenericTerm_theta_mem
import Theorems.hex_b6.hex_07.Thm_GlobalTheory_HL_MoveSame_indep
import Theorems.hex_f9.hex_f8.Thm_GlobalTheory_HL_StdLat_stdLat_spec
import Theorems.hex_06.hex_f9.Thm_GlobalTheory_HL_TermBasic_isSD_smul
import Theorems.hex_e1.hex_15.Thm_GlobalTheory_HL_TermBasic_map_mem
import Theorems.hex_4c.hex_51.Thm_GlobalTheory_HL_TermBasic_map_mem_iff
import Theorems.hex_83.hex_e8.Thm_GlobalTheory_HL_TermBasic_mem_smul
import Theorems.hex_22.hex_62.Thm_GlobalTheory_HL_TermBasic_self_mem
import Theorems.hex_84.hex_b1.Thm_GlobalTheory_HL_TermBasic_spanTo_top
import Theorems.hex_86.hex_eb.Thm_GlobalTheory_HL_TermBasic_trace_smul
import Theorems.hex_8b.hex_0c.Thm_GlobalTheory_LocOver_TermLat_change_of
import Theorems.hex_cd.hex_1b.Thm_GlobalTheory_LocOver_TermLat_dl_change
import Theorems.hex_49.hex_87.Thm_GlobalTheory_LocOver_TermLat_frame_of
import Theorems.hex_c4.hex_49.Thm_GlobalTheory_LocOver_TermLat_lset_of
import Theorems.hex_37.hex_af.Thm_GlobalTheory_LocOver_TermLat_selfDual_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
private theorem e_mem_lat_iff {P : FPair H r} {S : Frames M.L r k} (c : Coord P S) (Λ : Submodule M.L.O V) (v : V) :
    c.e v ∈ c.lat Λ ↔ v ∈ Λ := by
  constructor
  · intro h
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 h
    rwa [← c.e.injective hwv]
  · intro h
    exact Submodule.mem_map.2 ⟨v, h, rfl⟩
end GlobalTheory.LocOver.TermLat
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
section Coordinates
variable {P : FPair H r} {S : Frames M.L r k} (c : Coord P S)
private theorem lat_img_eq_grp_smul_lat (c : Coord P S) (m : V ≃ₗ[E] V) (Λ : Submodule M.L.O V) :
    c.lat (img m Λ) = c.grp m • c.lat Λ := by
  ext x
  rw [TermBasic.mem_smul]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨c.e z, (e_mem_lat_iff c Λ z).2 hz, CoordUnip.grp_apply c m z⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
    refine Submodule.mem_map.2 ⟨m z, Submodule.mem_map.2 ⟨z, hz, rfl⟩, ?_⟩
    exact (CoordUnip.grp_apply c m z).symm
end Coordinates
end GlobalTheory.LocOver.TermLat
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
section Coordinates
variable {P : FPair H r} {S : Frames M.L r k} (c : Coord P S)
private theorem mem_isomG_of_mem_Nof_frames {S : Frames M.L r k} (g : Fin (r + 1) → S.V) {m : S.GLV} (hm : m ∈ S.Nof g) :
    m ∈ isomG M.L S.Hm := by
  simp only [Frames.Nof, Subgroup.mem_inf] at hm
  exact hm.1.1
end Coordinates
end GlobalTheory.LocOver.TermLat
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
section Coordinates
variable {P : FPair H r} {S : Frames M.L r k} (c : Coord P S)
theorem term_over (hM : M.OK) (c : Coord P S) (hP : P.RelG (theta M)) (d : Datum P) (t : Term V M r)
    (ht : IsTermOver P d t) :
    H.IsTerm t ∧ (d.L : Set (H.Wb P.A.f)) = H.Lset t.abelian₂ P.A.f ∧
      (d.L' : Set (H.Wb P.B.f)) = H.Lset t.abelian₂ P.B.f := by
  haveI := hM.loc
  haveI := hM.char0
  unfold LocNG.FPair.RelG at hP
  obtain ⟨-, hD, hG, -, -, -, hN⟩ := hP
  unfold LocNG.FPair.NormsOK at hN
  obtain ⟨hTA, hA0, hTB, hB0, hNg⟩ := hN
  unfold IsTermOver at ht
  obtain ⟨hT, hT', ⟨n, hn, hfA, hLam⟩, ⟨n', hn', hfB, hLam'⟩, hgg⟩ := ht
  have tr := CoordUnip.transport M hM H r k P S c
  have trA := CoordInnerFst.transport M hM H r k P S c
  have trB := CoordInnerSnd.transport M hM H r k P S c
  have hli := (FrameBasic.main M.L r k S).1
  have hnS : c.grp n ∈ S.Nof S.f := (tr.2.1 n).1 hn
  have hnS' : c.grp n' ∈ S.Nof S.f' := (tr.2.2.1 n').1 hn'
  have hinA : S.IsInner S.f S.es (c.inn P.A.f d.L) := (trA.2.1 d.L).1 d.hL
  have hinB : S.IsInner S.f' S.es' (c.inn P.B.f d.L') := (trB.2.1 d.L').1 d.hL'
  have spA := StdLat.stdLat_spec M.L r k S S.f S.es (Or.inl ⟨rfl, rfl⟩) _ hinA
  have spB := StdLat.stdLat_spec M.L r k S S.f' S.es' (Or.inr ⟨rfl, rfl⟩) _ hinB
  have hlatA : c.lat t.abelian₂ = c.grp n • S.stdLat S.f S.es (c.inn P.A.f d.L) := by
    rw [hLam, lat_img_eq_grp_smul_lat, trA.2.2.2 d.L]
  have hlatB : c.lat t.abelian₂ = c.grp n' • S.stdLat S.f' S.es' (c.inn P.B.f d.L') := by
    rw [hLam', lat_img_eq_grp_smul_lat, trB.2.2.2 d.L']
  have hgA : ∀ a (j : Fin r), hf M.L S.Hm (S.f a) (S.f j.castSucc) = 0 := fun a j => by
    rw [S.gram]
    exact if_neg fun h => (Fin.castSucc_lt_last j).ne h.2
  have hgB : ∀ a (j : Fin r), hf M.L S.Hm (S.f' a) (S.f' j.castSucc) = 0 := fun a j => by
    rw [S.gram']
    exact if_neg fun h => (Fin.castSucc_lt_last j).ne h.2
  have hfrA : H.IsFrame t.abelian₂ r t.f t.T := by
    rw [hfA, hT]
    exact frame_of c P.A S.f c.f_eq hgA (by simpa using hli.comp Sum.inl Sum.inl_injective) n hnS t.abelian₂
      (fun x => by rw [hlatA]; exact TermBasic.trace_smul hgA hnS (spA.2.1 (r + 1) le_rfl) x) hTA hA0
  have hfrB : H.IsFrame t.abelian₂ r t.f' t.T' := by
    rw [hfB, hT']
    exact frame_of c P.B S.f' c.f'_eq hgB (by simpa using hli.comp Sum.inr Sum.inr_injective) n' hnS' t.abelian₂
      (fun x => by rw [hlatB]; exact TermBasic.trace_smul hgB hnS' (spB.2.1 (r + 1) le_rfl) x) hTB hB0
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := FrameOnto.exists_matrix S S.f S.T S.gram (c.grp n) hnS
  obtain ⟨s', ⟨hs0', hs1'⟩, hs'⟩ := FrameOnto.exists_matrix S S.f' S.T' S.gram' (c.grp n') hnS'
  have hDl : ∀ l, H.Dl t.f t.f' l = H.Dl P.A.f P.B.f l := fun l =>
    dl_change P.A.f P.B.f t.f t.f' s s' hs0 hs1 hs0' hs1'
      (fun j => by rw [hfA]; exact change_of c P.A S.f c.f_eq n s hs j)
      (fun j => by rw [hfB]; exact change_of c P.B S.f' c.f'_eq n' s' hs' j) l
  refine ⟨?_, ?_, ?_⟩
  · unfold HermSp.IsTerm
    refine ⟨?_, hfrA, hfrB, ?_, ?_, ?_⟩
    · exact selfDual_of c t.abelian₂ (by rw [hlatA]; exact TermBasic.isSD_smul S (mem_isomG_of_mem_Nof_frames S.f hnS) spA.1)
    · rw [hDl]
      exact hD
    · rw [show H.Gdet t.f t.f' t.T t.T' = H.Gdet P.A.f P.B.f P.A.T P.B.T by
        simp only [HermSp.Gdet, hDl, hT, hT']]
      exact hG
    · intro g hg
      obtain ⟨hu, hc⟩ := hNg g hg
      refine ⟨?_, ?_, (hgg g hg).1⟩
      · rw [hT, hT']
        exact hu
      · rw [hT, hT']
        exact hc
  · exact lset_of c P.A.f S.f S.es tr.2.2.2.2.2.1 tr.2.2.2.2.2.2.2.1 d.L t.abelian₂ n hnS hlatA spA.2.2
  · exact lset_of c P.B.f S.f' S.es' tr.2.2.2.2.2.2.1 tr.2.2.2.2.2.2.2.2 d.L' t.abelian₂ n' hnS' hlatB spB.2.2
end Coordinates
end GlobalTheory.LocOver.TermLat
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
theorem datum_of_lattice : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ (k : ℕ) (P : FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (theta M) → (∀ (d : Datum P) (t : Term V M r), IsTermOver P d t → H.IsTerm t ∧ (d.L : Set (H.Wb P.A.f)) = H.Lset t.abelian₂ P.A.f ∧ (d.L' : Set (H.Wb P.B.f)) = H.Lset t.abelian₂ P.B.f) ∧ ∀ (d d' : Datum P) (t t' : Term V M r), IsTermOver P d t → IsTermOver P d' t' → H.Lset t.abelian₂ P.A.f = H.Lset t'.abelian₂ P.A.f → H.Lset t.abelian₂ P.B.f = H.Lset t'.abelian₂ P.B.f → (∀ g, M.split = some g → H.iotaGraph g ⟨t.abelian₂, P.A.f, P.B.f, t.T, t.T'⟩ = H.iotaGraph g ⟨t'.abelian₂, P.A.f, P.B.f, t'.T, t'.T'⟩) → d = d' := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r k P hdim hP
  obtain ⟨S, ⟨c⟩⟩ := CoordExist.exists_coord M hM H r k P hdim hP
  refine ⟨fun d t ht => term_over hM c hP d t ht, ?_⟩
  intro d d' t t' ht ht' hA hB hio
  obtain ⟨-, hdA, hdB⟩ := term_over hM c hP d t ht
  obtain ⟨-, hdA', hdB'⟩ := term_over hM c hP d' t' ht'
  have h1 : d.L = d'.L := SetLike.coe_injective (by rw [hdA, hdA', hA])
  have h2 : d.L' = d'.L' := SetLike.coe_injective (by rw [hdB, hdB', hB])
  have h3 : d.io = d'.io := by
    cases hs : M.split with
    | none => rw [d.io_L hs, d'.io_L hs]
    | some g =>
      have e1 := ht
      have e2 := ht'
      unfold IsTermOver at e1 e2
      rw [← (e1.2.2.2.2 g hs).2, ← (e2.2.2.2.2 g hs).2]
      exact hio g hs
  rcases d with ⟨L1, L1', hL1, hL1', io1, hio1⟩
  rcases d' with ⟨L2, L2', hL2, hL2', io2, hio2⟩
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl
end GlobalTheory.LocOver.TermLat
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
noncomputable section
namespace GlobalTheory.HL.GenericTerm
theorem generic_terms : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r k : ℕ) (P : LocNG.FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (LocNG.theta M) → ∀ (f f' : Fin (r + 1) → V), (∃ n ∈ P.A.N, f = fun b => n (P.A.f b)) → (∃ n' ∈ P.B.N, f' = fun b => n' (P.B.f b)) → ∀ Λ : Submodule M.L.O V, ((H.IsSelfDual Λ ∧ Λ.FG ∧ (∀ i, H.MMfam (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) i ∈ Λ) ∧ ¬ LocNG.BBne (H := H) (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r)) ↔ ∃ d : LocNG.Datum P, LocNG.IsTermOver P d (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) ∧ ¬ LocNG.BBne (H := H) (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r)) ∧ ∀ d d' : LocNG.Datum P, LocNG.IsTermOver P d (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) → LocNG.IsTermOver P d' (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) → d = d' := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r k P hrk hP f f' hf hf' Λ
  letI := hM.loc
  haveI := hM.char0
  obtain ⟨S, ⟨c⟩⟩ := CoordExist.exists_coord M hM H r k P hrk hP
  obtain ⟨hth, hNA, hNB, -, -, -, -, -, -⟩ := CoordUnip.transport M hM H r k P S c
  have hTL := GlobalTheory.LocOver.TermLat.datum_of_lattice M hM H r k P hrk hP
  have hθ : LocNG.theta M ≠ 0 := by rw [hth]; exact CoordTermWt.th_ne S
  refine ⟨⟨fun hL => ?_, fun hR => ?_⟩, fun d d' hd hd' => ?_⟩
  rotate_left
  ·
    obtain ⟨d, hd, hbb⟩ := hR
    obtain ⟨hT, -, -⟩ := hTL.1 d _ hd
    obtain ⟨hsd, hfr, hfr', -, -, hadm⟩ := hT
    refine ⟨hsd, hsd.1, ?_, hbb⟩
    refine (CoordTermWt.fam_mem (H := H) _ Λ).2 ⟨hfr.1.1, fun b => ?_⟩
    rcases hs : M.split with _ | g
    · have h1 : LocNG.theta M = 1 := by simp [LocNG.theta, hs]
      rw [h1, inv_one, map_one, one_smul]
      exact Λ.sub_mem (hfr'.1.1 b) (hfr.1.1 b)
    · have h1 : LocNG.theta M = (g.q : F) := by simp [LocNG.theta, hs]
      obtain ⟨y, hy, e⟩ := (CoordTerm.mem_smulLat (H := H) _ Λ _).1 ((hadm g hs).2.2 b)
      show algebraMap F E (LocNG.theta M)⁻¹ • (f' b - f b) ∈ Λ
      rw [show f' b - f b = _ from e, smul_smul, ← map_mul, ← h1, inv_mul_cancel₀ hθ, map_one, one_smul]
      exact hy
  ·
    exact hTL.2 d d' _ _ hd hd' rfl rfl (fun _ _ => rfl)
  · obtain ⟨hsd, -, hmm, hbb⟩ := hL
    obtain ⟨n0, hn0, rfl⟩ := hf
    obtain ⟨n0', hn0', rfl⟩ := hf'

    have hg : ∀ a (j : Fin r), hf M.L S.Hm (S.f a) (S.f j.castSucc) = 0 := fun a j => by
      simp [S.gram, Fin.castSucc_ne_last]
    have hg' : ∀ a (j : Fin r), hf M.L S.Hm (S.f' a) (S.f' j.castSucc) = 0 := fun a j => by
      simp [S.gram', Fin.castSucc_ne_last]
    have hN : c.grp n0 ∈ S.N := (hNA n0).1 hn0
    have hN' : c.grp n0' ∈ S.N' := (hNB n0').1 hn0'
    have hNf : ∀ b, c.grp n0 (S.f b) = c.e (n0 (P.A.f b)) := fun b => by rw [c.f_eq, CoordTerm.grp_e]
    have hNf' : ∀ b, c.grp n0' (S.f' b) = c.e (n0' (P.B.f b)) := fun b => by
      rw [c.f'_eq, CoordTerm.grp_e]
    set t : Term V M r := ⟨Λ, fun b => n0 (P.A.f b), fun b => n0' (P.B.f b), P.A.T, P.B.T⟩ with ht
    obtain ⟨hfm, hdm⟩ := (CoordTermWt.fam_mem (H := H) t Λ).1 hmm
    have hfm' : ∀ b, n0' (P.B.f b) ∈ Λ := fun b => by
      have h1 : n0' (P.B.f b) = n0 (P.A.f b) +
          algebraMap F E (LocNG.theta M) • (algebraMap F E (LocNG.theta M)⁻¹ • (t.f' b - t.f b)) := by
        rw [smul_smul, ← map_mul, mul_inv_cancel₀ hθ, map_one, one_smul]
        simp [ht]
      rw [h1]
      exact Λ.add_mem (hfm b) (Λ.smul_mem (⟨_, theta_mem M⟩ : M.L.O) (hdm b))
    have hli := MoveSame.indep S hN hN'
    have hsdc := isSD_lat c Λ hsd

    have hMc : ∀ y ∈ Λ, y ∈ Submodule.span E (Set.range (H.MMfam t)) →
        c.e y ∈ S.Mof (fun b => c.grp n0 (S.f b)) (fun b => c.grp n0' (S.f' b)) := by
      intro y hy hyE
      have hyO : y ∈ Submodule.span M.L.O (Set.range (H.MMfam t)) := by
        by_contra h
        exact hbb ⟨y, hy, hyE, h⟩
      have e1 : (fun b => c.grp n0 (S.f b)) = fun b => c.e (t.f b) := funext hNf
      have e2 : (fun b => c.grp n0' (S.f' b)) = fun b => c.e (t.f' b) := funext hNf'
      rw [e1, e2, ← CoordTermWt.lat_span c t]
      exact (CoordTerm.mem_lat c _ y).2 hyO
    have hfE := ((CoordTermWt.fam_mem (H := H) t (Submodule.span E (Set.range (H.MMfam t)))).1
      (fun i => Submodule.subset_span ⟨i, rfl⟩))
    have htr : ∀ x, (x ∈ c.lat Λ ∧ x ∈ S.spanTo S.f (r + 1)) ↔
        x ∈ Submodule.span M.L.O (Set.range fun b => c.grp n0 (S.f b)) := by
      intro x
      constructor
      · rintro ⟨hx, hxs⟩
        have hx' : (c.grp n0).symm x ∈ S.spanTo S.f (r + 1) :=
          (TermBasic.map_mem_iff hg hN (r + 1) _).1 (by simpa using hxs)
        rw [TermBasic.spanTo_top] at hx'
        obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hx'
        have hxα : x = ∑ i, α i • c.grp n0 (S.f i) := by
          have := congrArg (c.grp n0) hα
          simpa [map_sum, map_smul] using this.symm
        obtain ⟨y, rfl⟩ := c.e.surjective x
        have hy : y ∈ Λ := (CoordTerm.mem_lat c Λ y).1 hx
        have hyα : y = ∑ i, α i • t.f i := by
          apply c.e.injective
          rw [hxα, map_sum]
          simp only [map_smul, hNf]
          rfl
        have hyE : y ∈ Submodule.span E (Set.range (H.MMfam t)) := by
          rw [hyα]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hfE.1 i)
        refine (mem_span_of_Mof S hli (hMc y hy hyE)).1 ?_
        rw [hxα]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · intro hx
        refine ⟨(Submodule.span_le.2 ?_) hx, ?_⟩
        · rintro _ ⟨b, rfl⟩
          show c.grp n0 (S.f b) ∈ c.lat Λ
          rw [hNf, CoordTerm.mem_lat]
          exact hfm b
        · have h1 : Submodule.span M.L.O (Set.range fun b => c.grp n0 (S.f b)) ≤
              (S.spanTo S.f (r + 1)).restrictScalars M.L.O := by
            refine Submodule.span_le.2 ?_
            rintro _ ⟨b, rfl⟩
            exact TermBasic.map_mem hg hN (r + 1) (TermBasic.self_mem S S.f b.2)
          exact h1 hx
    have htr' : ∀ x, (x ∈ c.lat Λ ∧ x ∈ S.spanTo S.f' (r + 1)) ↔
        x ∈ Submodule.span M.L.O (Set.range fun b => c.grp n0' (S.f' b)) := by
      intro x
      constructor
      · rintro ⟨hx, hxs⟩
        have hx' : (c.grp n0').symm x ∈ S.spanTo S.f' (r + 1) :=
          (TermBasic.map_mem_iff hg' hN' (r + 1) _).1 (by simpa using hxs)
        rw [TermBasic.spanTo_top] at hx'
        obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hx'
        have hxα : x = ∑ i, α i • c.grp n0' (S.f' i) := by
          have := congrArg (c.grp n0') hα
          simpa [map_sum, map_smul] using this.symm
        obtain ⟨y, rfl⟩ := c.e.surjective x
        have hy : y ∈ Λ := (CoordTerm.mem_lat c Λ y).1 hx
        have hyα : y = ∑ i, α i • t.f' i := by
          apply c.e.injective
          rw [hxα, map_sum]
          simp only [map_smul, hNf']
          rfl
        have hyE : y ∈ Submodule.span E (Set.range (H.MMfam t)) := by
          rw [hyα]
          refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
          have h1 : t.f' i = t.f i +
              algebraMap F E (LocNG.theta M) • (algebraMap F E (LocNG.theta M)⁻¹ • (t.f' i - t.f i)) := by
            rw [smul_smul, ← map_mul, mul_inv_cancel₀ hθ, map_one, one_smul]
            abel
          rw [h1]
          exact Submodule.add_mem _ (hfE.1 i) (Submodule.smul_mem _ _ (hfE.2 i))
        refine (mem_span_of_Mof S hli (hMc y hy hyE)).2 ?_
        rw [hxα]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · intro hx
        refine ⟨(Submodule.span_le.2 ?_) hx, ?_⟩
        · rintro _ ⟨b, rfl⟩
          show c.grp n0' (S.f' b) ∈ c.lat Λ
          rw [hNf', CoordTerm.mem_lat]
          exact hfm' b
        · have h1 : Submodule.span M.L.O (Set.range fun b => c.grp n0' (S.f' b)) ≤
              (S.spanTo S.f' (r + 1)).restrictScalars M.L.O := by
            refine Submodule.span_le.2 ?_
            rintro _ ⟨b, rfl⟩
            exact TermBasic.map_mem hg' hN' (r + 1) (TermBasic.self_mem S S.f' b.2)
          exact h1 hx

    obtain ⟨A, hA, n₁, hn₁, hn₁f, e1⟩ :=
      FrameLift.lift M.L r k S S.f S.es (Or.inl ⟨rfl, rfl⟩) (c.lat Λ) hsdc _ hN htr
    obtain ⟨A', hA', n₁', hn₁', hn₁f', e1'⟩ :=
      FrameLift.lift M.L r k S S.f' S.es' (Or.inr ⟨rfl, rfl⟩) (c.lat Λ) hsdc _ hN' htr'
    have hW : S.IsTermW (A, A', S.graphOf (c.lat Λ)) (c.lat Λ) n₁ n₁' := by
      refine ⟨hA, hA', hn₁, hn₁', e1, e1', fun b => ?_, rfl⟩
      rw [hn₁f, hn₁f', hNf, hNf', ← map_sub, CoordTerm.inTh_iff, ← hth, CoordTerm.mem_smulLat]
      refine ⟨_, hdm b, ?_⟩
      rw [smul_smul, ← map_mul, mul_inv_cancel₀ hθ, map_one, one_smul]
    obtain ⟨d, hd⟩ := (CoordTermWt.terms_correspond M hM H r k P S c).2.2 _ _ ⟨(n₁, n₁'), hW⟩
    have hW2 : S.IsTermW (c.dat d) (c.lat Λ) (c.grp (c.grp.symm n₁)) (c.grp (c.grp.symm n₁')) := by
      rw [← hd, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      exact hW
    obtain ⟨hto, -⟩ := (CoordTerm.isTermW_iff M hM H r k P S c d _ _ Λ).2 hW2
    have e3 : (fun b => (c.grp.symm n₁) (P.A.f b)) = fun b => n0 (P.A.f b) :=
      funext fun b => c.e.injective (by
        rw [← CoordTerm.grp_e, MulEquiv.apply_symm_apply, ← c.f_eq, hn₁f, hNf])
    have e4 : (fun b => (c.grp.symm n₁') (P.B.f b)) = fun b => n0' (P.B.f b) :=
      funext fun b => c.e.injective (by
        rw [← CoordTerm.grp_e, MulEquiv.apply_symm_apply, ← c.f'_eq, hn₁f', hNf'])
    rw [e3, e4] at hto
    exact ⟨d, hto, hbb⟩
end GlobalTheory.HL.GenericTerm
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
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
set_option maxHeartbeats 1000000
theorem solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r k : ℕ) (P : LocNG.FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (LocNG.theta M) → ∀ (f f' : Fin (r + 1) → V), (∃ n ∈ P.A.N, f = fun b => n (P.A.f b)) → (∃ n' ∈ P.B.N, f' = fun b => n' (P.B.f b)) → ∀ Λ : Submodule M.L.O V, ((H.IsSelfDual Λ ∧ Λ.FG ∧ (∀ i, H.MMfam (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) i ∈ Λ) ∧ ¬ LocNG.BBne (H := H) (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r)) ↔ ∃ d : LocNG.Datum P, LocNG.IsTermOver P d (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) ∧ ¬ LocNG.BBne (H := H) (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r)) ∧ ∀ d d' : LocNG.Datum P, LocNG.IsTermOver P d (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) → LocNG.IsTermOver P d' (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) → d = d' := by
  first | exact @GlobalTheory.HL.GenericTerm.generic_terms | exact GlobalTheory.HL.GenericTerm.generic_terms | (intros; apply GlobalTheory.HL.GenericTerm.generic_terms <;> assumption)
