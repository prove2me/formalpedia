-- Prove2me | solution 1 for GlobalTheory.T.exists_coordinates_valueLattices_eq_weylLattices
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:07:27.107648+00:00
-- url     : https://prove2.me/submissions/e7b8a813-0a77-444e-9e2f-22a60d76c68f

import Mathlib
import Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLattices
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLatticesStatement
import Theorems.hex_30.hex_af.Thm_Formalism_GradedWeylDivisibility_blockActTensor
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_6a.hex_26.Thm_Formalism_L2_Col_Deco_Ok_L_lattice
import Theorems.hex_a6.hex_8a.Thm_Formalism_L2_Col_Deco_Ok_LshKer_lattice
import Theorems.hex_bb.hex_80.Thm_Formalism_L2_Col_Deco_Ok_Lsh_lattice
import Theorems.hex_87.hex_c2.Thm_Formalism_L2_Col_Deco_Ok_locP_Lsh
import Theorems.hex_d4.hex_88.Thm_Formalism_L2_Col_Deco_Ok_locP_LshKer_ne
import Theorems.hex_09.hex_99.Thm_Formalism_L2_Col_Deco_Ok_locP_LshKer_self
import Theorems.hex_6c.hex_07.Thm_Formalism_L2_Col_dualFr_le_locP
import Theorems.hex_e4.hex_65.Thm_Formalism_L2_Col_localization_le_of_le_localization
import Theorems.hex_43.hex_ae.Thm_Formalism_L2_Col_tauLat_le_locP
import Theorems.hex_ff.hex_95.Thm_Formalism_L2_DIV_basisAtEx
import Theorems.hex_b6.hex_0c.Thm_Formalism_L2_DIV_bc_mem_below
import Theorems.hex_24.hex_d8.Thm_Formalism_L2_DIV_du_dualFr_lattice
import Theorems.hex_bd.hex_74.Thm_Formalism_L2_DIV_nabDelLoc
import Theorems.hex_11.hex_ff.Thm_Formalism_L2_DIV_tauLatLattice
import Theorems.hex_b2.hex_bd.Thm_Formalism_MainNotions_product_first_zeroth_parts_natW_wSh
import Theorems.hex_49.hex_e1.Thm_GlobalTheory_LvT_Built_ValLat_co_eq_iff
import Theorems.hex_63.hex_46.Thm_GlobalTheory_LvT_Built_ValLat_exists_map
import Theorems.hex_dc.hex_f7.Thm_GlobalTheory_LvT_Built_ValLat_exists_sepElt
import Theorems.hex_84.hex_99.Thm_GlobalTheory_LvT_Built_ValLat_forms_iff
import Theorems.hex_c8.hex_48.Thm_GlobalTheory_LvT_Built_ValLat_gm_basis
import Theorems.hex_52.hex_7b.Thm_GlobalTheory_LvT_Built_ValLat_gm_unit
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_LvT_Built_ValLat_isBasisAt_iff
import Theorems.hex_f5.hex_11.Thm_GlobalTheory_LvT_Built_ValLat_ker_iff
import Theorems.hex_cb.hex_34.Thm_GlobalTheory_LvT_Built_ValLat_locP_Lsh_off
import Theorems.hex_77.hex_2b.Thm_GlobalTheory_LvT_Built_ValLat_localization_kerAt_eq
import Theorems.hex_5a.hex_36.Thm_GlobalTheory_LvT_Built_ValLat_map_actP
import Theorems.hex_8b.hex_c2.Thm_GlobalTheory_LvT_Built_ValLat_mem_VV_of_locP
import Theorems.hex_67.hex_7b.Thm_GlobalTheory_LvT_Built_ValLat_mem_intSpan_iff
import Theorems.hex_a5.hex_26.Thm_GlobalTheory_LvT_Built_ValLat_mem_localization_delAtr
import Theorems.hex_8f.hex_90.Thm_GlobalTheory_LvT_Built_ValLat_mem_woff
import Theorems.hex_17.hex_4f.Thm_GlobalTheory_LvT_Built_ValLat_mov_eq
import Theorems.hex_a6.hex_f1.Thm_GlobalTheory_LvT_Built_ValLat_valIn_iff
import Theorems.hex_17.hex_c4.Thm_GlobalTheory_LvT_Built_ValLat_wl_hom
import Theorems.hex_69.hex_c3.Thm_GlobalTheory_LvT_Built_ValLat_wl_zeta
import Theorems.hex_19.hex_3b.Thm_GlobalTheory_LvT_Built_ValLat_woff_act
import Theorems.hex_27.hex_b1.Thm_GlobalTheory_LvT_Inh_resChar_eq_of_mem_plEq
import Theorems.hex_de.hex_4c.Thm_GlobalTheory_TilClass_mem_ValC_iff
import Theorems.hex_b1.hex_d5.Thm_GlobalTheory_TilClass_polOf_fnOf_one
import Theorems.hex_79.hex_80.Thm_GlobalTheory_TilClass_trFr_fnOf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
end GlobalTheory.LvT.Built.ValLat
end
end
section
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
include R
end GlobalTheory.LvT.Built.ValLat
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Glue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Glue
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Fin
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Fin
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Glue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Glue
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Glue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Glue
end Formalism.L2.Col
end
end
section
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions
section Space
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
end Space
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
theorem frame_iff (v : B.ch.A.vT) (s : Set (Fin (D.R.N i) → (M.Lc v).K)) (L : Submodule (𝓞 B.E) (Fin (D.R.N i) → B.E))
    (hs : ∀ x, (fun a => R.iK v (x a)) ∈ s ↔ x ∈ localization₂ (B.pr v).1.asIdeal L) (g : GL (Fin (D.R.N i)) B.E) :
    M.IsFrameS v (Matrix.GeneralLinearGroup.map (R.iK v).toRingHom g) s ↔ IsBasisAt (B.pr v).1 L g := by
  rw [isBasisAt_iff]
  have e : ∀ x : Fin (D.R.N i) → B.E,
      (Matrix.GeneralLinearGroup.map (R.iK v).toRingHom g).val *ᵥ (fun a => R.iK v (x a)) =
        fun a => R.iK v ((g.val *ᵥ x) a) := fun x =>
    funext fun a => (RingHom.map_mulVec (R.iK v).toRingHom g.val x a).symm
  have e2 : ∀ x : Fin (D.R.N i) → B.E, (fun a => R.iK v (x a)) ∈ (M.Lc v).std (D.R.N i) ↔
      ∀ a, (B.pr v).1.valuation B.E (x a) ≤ 1 := by
    intro x
    unfold LocF.std
    rw [Submodule.mem_pi]
    refine forall_congr' fun a => ?_
    rw [← R.iK_O, Submodule.mem_one]
    exact ⟨fun h => by obtain ⟨y, hy⟩ := h trivial; exact hy ▸ y.2, fun h _ => ⟨⟨_, h⟩, rfl⟩⟩
  unfold PtModel.IsFrameS
  constructor
  · intro h x
    rw [← hs, ← e, h, e2]
  · intro h y
    obtain ⟨x, rfl⟩ : ∃ x : Fin (D.R.N i) → B.E, y = fun a => R.iK v (x a) :=
      ⟨fun a => (R.iK v).symm (y a), funext fun a => ((R.iK v).apply_symm_apply _).symm⟩
    rw [e, hs, h, e2]
end GlobalTheory.LvT.Built.ValLat
end
end
section
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
variable (B i)
end GlobalTheory.LvT.Built.ValLat
end
end
section
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
theorem valB_iff (hS : B.Sees) {w : D.what₂.places.Pl} (hw : OverT B.ch w) (V : Finset B.ch.A.vT) (p : M.Pt)
    {L : Submodule (𝓞 B.E) (Fin (D.R.N i) → B.E)} (hL : Submodule.IsLattice B.E L)
    (hs : ∀ v x, (fun a => R.iK v (x a)) ∈ (open Classical in
      if B.ch.fm.seenP w = true ∧ v ∉ V then ((p.2 v).1.L : Set _) else (p.2 v).ker) ↔ x ∈ localization₂ (B.pr v).1.asIdeal L)
    (y : M.Val) :
    y ∈ (coord R hS).valB w V p ↔ y ∈ wl M w (if B.Z.seenP w then L else dual (hStd B.E _) L) := by
  have hL' : Submodule.IsLattice B.E (if B.Z.seenP w then L else dual (hStd B.E _) L) := by
    split_ifs
    · exact hL
    · exact dual_lattice hL
  have key : ∀ g : B.ch.A.vT → GL (Fin (D.R.N i)) B.E, (∀ v, IsBasisAt (B.pr v).1 L (g v)) → ∀ F : B.V i,
      F ∈ B.valAt w i (if B.Z.seenP w then L else dual (hStd B.E _) L) ↔
      ∃ z ∈ localization₂ (D.plEq w).asIdeal (delStd D.what₂.LL (B.lam i)), F.1 = actP (B.lam i) (fun τ =>
        gm R w ((B.ch.fm.tauOf w).symm τ)
          (Matrix.GeneralLinearGroup.map (R.iK _).toRingHom (g ((B.ch.fm.tauOf w).symm τ)))) z := by
    intro g hg F
    refine mem_localization_delAtr B.emb (B.lam i) (D.plEq w) hL' _ (fun τ => ?_) F
    have := gm_basis R hS hw hL ((B.ch.fm.tauOf w).symm τ) (hg _)
    rwa [Equiv.apply_symm_apply] at this
  constructor
  · rintro ⟨h, hh, z, hz, e⟩
    choose g hg using fun v => exists_map R v (h v)
    obtain rfl : h = _ := funext hg
    obtain ⟨z₀, hz₀, rfl⟩ := (mem_intSpan_iff D w _ _ (natW_lam B i) z).1 hz
    rw [mov_eq, ← map_actP] at e
    let F : B.V i := ⟨_, polyAction_mem_VV (B.lam i) (fun τ =>
        gm R w ((B.ch.fm.tauOf w).symm τ)
          (Matrix.GeneralLinearGroup.map (R.iK _).toRingHom (g ((B.ch.fm.tauOf w).symm τ))))
        (mem_VV_of_locP _ _ hz₀)⟩
    exact ⟨F, (key g (fun v => (frame_iff R v _ L (hs v) _).1 (hh v)) F).2 ⟨z₀, hz₀, rfl⟩, (co_eq_iff R y F).1 e⟩
  · rintro ⟨F, hF, e⟩
    choose g hg using fun v : B.ch.A.vT => basisAtEx B.E _ L hL (B.pr v).1
    obtain ⟨z₀, hz₀, hFz⟩ := (key g hg F).1 hF
    refine ⟨fun v => Matrix.GeneralLinearGroup.map (R.iK v).toRingHom (g v),
      fun v => (frame_iff R v _ L (hs v) _).2 (hg v), _, (mem_intSpan_iff D w _ _ (natW_lam B i) _).2 ⟨z₀, hz₀, rfl⟩, ?_⟩
    rw [mov_eq, ← map_actP, ← hFz]
    exact (co_eq_iff R y F).2 e
end GlobalTheory.LvT.Built.ValLat
end
end
section
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
theorem valB_single (hS : B.Sees) {w : D.what₂.places.Pl} (hw : OverT B.ch w) (hs : B.Z.seenP w = true) (v : B.ch.A.vT) (b)
    (d : (B.I.S i).D b) (y : M.Val) :
    y ∈ (coord R hS).valB w {v} (R.pt b d) ↔ y ∈ wl M w ((B.J.A i).ker b d (B.pr v)) := by
  have hd := (B.hJ.tied i).ok b d
  obtain ⟨a, ha⟩ := exists_sepElt sp.nonconj
  have := valB_iff R hS hw {v} (R.pt b d) (hd.LshKer_lattice ha (B.pr v)) (fun v' x => by
    by_cases h : v' = v
    · subst h
      rw [if_neg fun h => h.2 (Finset.mem_singleton_self _), hd.locP_LshKer_self ha, localization_kerAt_eq hd]
      exact ker_iff R b d v' x
    · rw [if_pos ⟨hs, fun h' => h (Finset.mem_singleton.1 h')⟩, hd.locP_LshKer_ne ha (P := B.pr v) (Q := B.pr v') h,
        hd.locP_Lsh ha (B.pr v')]
      exact R.pt_L b d v' x) y
  rw [if_pos hs] at this
  rw [(B.hJ.tied i).ker_eq]
  exact this
end GlobalTheory.LvT.Built.ValLat
end
end
section
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
theorem valIs (hS : B.Sees) : R.ValIs (coord R hS) where
  dual w hw b d y := by
    have hd := (B.hJ.tied i).ok b d
    obtain ⟨a, ha⟩ := exists_sepElt sp.nonconj
    by_cases hs : B.Z.seenP w = true
    · have := valB_iff R hS hw ∅ (R.pt b d) hd.Lsh_lattice (fun v x => by
        rw [if_pos ⟨hs, Finset.notMem_empty v⟩, hd.locP_Lsh ha (B.pr v)]
        exact R.pt_L b d v x) y
      rw [if_pos hs] at this
      rw [(B.hJ.tied i).Lsh_eq]
      exact this
    · have := valB_iff R hS hw ∅ (R.pt b d) hd.L_lattice (fun v x => by
        rw [if_neg fun h => hs h.1]
        exact ker_iff R b d v x) y
      rw [if_neg hs] at this
      rw [(B.hJ.tied i).Lsh_eq]
      exact this
  ker w hw hs b d y := by
    have := valB_iff R hS hw Finset.univ (R.pt b d) ((B.hJ.tied i).ok b d).L_lattice (fun v x => by
      rw [if_neg fun h => h.2 (Finset.mem_univ v)]
      exact ker_iff R b d v x) y
    rw [if_pos hs] at this
    exact this
end GlobalTheory.LvT.Built.ValLat
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Moves2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Moves2
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.LogVandermondeBounds
section G3
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K)
theorem round_locP_congr (lam : ι → DomWeight n) (w : HeightOneSpectrum (𝓞 K)) {L L' : Submodule (𝓞 E) (Fin n → E)}
    (hL : Submodule.IsLattice E L) (hL' : Submodule.IsLattice E L') (h : SameBelow emb w L L') :
    localization₂ w.asIdeal (delAtr emb lam L) = localization₂ w.asIdeal (delAtr emb lam L') ∧
      localization₂ w.asIdeal (nabAtr emb lam L) = localization₂ w.asIdeal (nabAtr emb lam L') := by
  have hA : ∀ τ, Submodule.IsLattice K (tauLat emb τ L) := fun τ => tauLatLattice E K ι n emb τ L hL
  have hA' : ∀ τ, Submodule.IsLattice K (tauLat emb τ L') := fun τ => tauLatLattice E K ι n emb τ L' hL'
  have hM : ∀ τ, Submodule.IsLattice K (dualFr (tauLat emb τ L)) := fun τ => du_dualFr_lattice basisAtEx _ (hA τ)
  have hM' : ∀ τ, Submodule.IsLattice K (dualFr (tauLat emb τ L')) := fun τ => du_dualFr_lattice basisAtEx _ (hA' τ)
  have hloc : ∀ τ, localization₂ w.asIdeal (dualFr (tauLat emb τ L)) = localization₂ w.asIdeal (dualFr (tauLat emb τ L')) := by
    intro τ
    apply le_antisymm
    · exact localization_le_of_le_localization w (dualFr_le_locP w (hA' τ).fg (tauLat_le_locP emb w τ (h τ).2))
    · exact localization_le_of_le_localization w (dualFr_le_locP w (hA τ).fg (tauLat_le_locP emb w τ (h τ).1))
  choose B hB using fun τ => basisAtEx K n _ (hM τ) w
  have hB' : ∀ τ, IsBasisAt w (dualFr (tauLat emb τ L')) (B τ) := fun τ => (hloc τ).symm.trans (hB τ)
  have h1 := nabDelLoc K ι n lam _ hM w B hB
  have h2 := nabDelLoc K ι n lam _ hM' w B hB'
  constructor
  · ext x
    change (∃ s, s ∈ w.asIdeal.primeCompl ∧ (s • x).1 ∈ delP lam _) ↔ (∃ s, s ∈ w.asIdeal.primeCompl ∧ (s • x).1 ∈ delP lam _)
    have e : x.1 ∈ localization₂ w.asIdeal (delP lam fun τ => dualFr (tauLat emb τ L)) ↔
        x.1 ∈ localization₂ w.asIdeal (delP lam fun τ => dualFr (tauLat emb τ L')) := by rw [h1.2, h2.2]
    exact e
  · ext x
    change (∃ s, s ∈ w.asIdeal.primeCompl ∧ (s • x).1 ∈ nabP lam _) ↔ (∃ s, s ∈ w.asIdeal.primeCompl ∧ (s • x).1 ∈ nabP lam _)
    have e : x.1 ∈ localization₂ w.asIdeal (nabP lam fun τ => dualFr (tauLat emb τ L)) ↔
        x.1 ∈ localization₂ w.asIdeal (nabP lam fun τ => dualFr (tauLat emb τ L')) := by rw [h1.1, h2.1]
    exact e
end G3
end Formalism.L2.Col
end
end
section
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
section Deco
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST : Finset (HeightOneSpectrum (𝓞 E))}
theorem delAtr_off {K ι : Type} [Field K] [NumberField K] [Fintype ι] (emb : ι → E →+* K) (lam : ι → DomWeight n)
    {d d' : Deco E n ST ∅} (hd : d.Ok) (hd' : d'.Ok) {T : ℕ} (hT : ∀ P ∈ ST, (T : 𝓞 E) ∈ P.asIdeal)
    (h : SameOff ST d.N d'.N) {w : HeightOneSpectrum (𝓞 K)} (hw : (T : 𝓞 K) ∉ w.asIdeal) :
    localization₂ w.asIdeal (delAtr emb lam d.Lsh) = localization₂ w.asIdeal (delAtr emb lam d'.Lsh) := by
  refine (round_locP_congr emb lam w hd.Lsh_lattice hd'.Lsh_lattice fun τ => ?_).1
  have hQ : (T : 𝓞 E) ∉ (bcBelow (emb τ) w).asIdeal := by rwa [bc_mem_below, map_natCast]
  have e : localization₂ (bcBelow (emb τ) w).asIdeal d.Lsh = localization₂ (bcBelow (emb τ) w).asIdeal d'.Lsh := by
    rw [locP_Lsh_off hd hT hQ, locP_Lsh_off hd' hT hQ]
    refine h _ fun P hP => ⟨?_, ?_⟩
    · rintro e
      exact hQ (e ▸ hT P hP)
    · rintro e
      apply hQ
      rw [e, mem_conjP, map_natCast]
      exact hT P hP
  constructor
  · intro x hx
    exact (mem_locP _ _ _).1 (e ▸ le_locP _ _ hx)
  · intro x hx
    exact (mem_locP _ _ _).1 (e ▸ le_locP _ _ hx)
end Deco
end GlobalTheory.LvT.Built.ValLat
end
end
section
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
theorem woff_pt {w : D.what₂.places.Pl} (hw : ¬ OverT B.ch w) (b) (d : (B.I.S i).D b) (y : M.Val) :
    y ∈ woff R w (R.pt b d).1 ↔ y ∈ wl M w ((B.I.S i).Lsh b d) := by
  rw [mem_woff]
  constructor
  · intro h
    have := h 1 b d (by rw [one_smul])
    rwa [inv_one, map_one, Module.End.one_apply] at this
  · intro hy g b' d' h
    obtain ⟨ζ, g', rfl⟩ := R.gen b' g
    rw [mul_smul, ← R.pt_smul] at h
    obtain rfl := R.idx _ _ _ _ _ h
    obtain ⟨k, hk, -, hr⟩ := (R.fst _ _ _ _).1 h
    have hT : ((B.J.T : ℕ) : 𝓞 D.what₂.LL) ∉ (D.plEq w).asIdeal := fun hm =>
      hw (GlobalTheory.LvT.Inh.resChar_eq_of_mem_plEq D w B.hJ.T_prime hm)
    have e1 : (B.I.S i).Lsh b' (k • g' • d') = (B.I.S i).Lsh b' (g' • d') := by
      ext x
      have := (B.hI.step i).lsh_smul b' k (g' • d') x
      rwa [hk, Units.val_one, Matrix.one_mulVec] at this
    have e2 : B.valAt w i ((B.I.S i).Lsh b' (g' • d')) = B.valAt w i ((B.I.S i).Lsh b' d) := by
      rw [← e1, (B.hJ.tied i).Lsh_eq, (B.hJ.tied i).Lsh_eq]
      exact delAtr_off B.emb (B.lam i) ((B.hJ.tied i).ok _ _) ((B.hJ.tied i).ok _ _) sp.T_mem (sp.off_lat _ _ _ hr) hT
    have h1 : y ∈ wl M w ((B.I.S i).Lsh b' (g' • d')) := by
      obtain ⟨F, hF, e⟩ := hy
      exact ⟨F, by rw [e2]; exact hF, e⟩
    have h2 := wl_hom R w b' g'⁻¹ _ (wl_zeta R w _ ζ⁻¹ h1)
    rwa [inv_smul_smul, ← Module.End.mul_apply, ← map_mul, map_inv, map_inv, ← _root_.mul_inv_rev] at h2
end GlobalTheory.LvT.Built.ValLat
end
end
section
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
theorem coord_ok (hS : B.Sees) : (coord R hS).Ok where
  act_co w _ g := by
    obtain ⟨γ, ζ, hγ, hl, ha⟩ := R.rat g
    obtain ⟨k, hk, h⟩ := (isOfFinOrder_iff_pow_eq_one).1 ((CommGroup.mem_torsion _).1 ζ.2)
    refine ⟨((ζ.1 : (D.what₂.LL)ˣ) : D.what₂.LL), k, hk, by rw [← Units.val_pow_eq_pow_val, h, Units.val_one], fun y => ?_⟩
    obtain ⟨F, hF⟩ := exists_pol R y
    have h1 := GlobalTheory.TilClass.trFr_fnOf B.emb D.what₂.embLL (B.lam i) γ ζ.1 F
    rw [← hF, ← map_smul] at h1
    have h2 : co M (M.act g y) = _ := co_of_eq ((ha y).trans h1)
    have h3 : co M y = _ := co_of_eq hF
    show co M (M.act g y) = _ • (coord R hS).mov w (fun v => M.loc v g) (co M y)
    rw [h2, h3, mov_eq]
    simp only [hl, gm_unit R w hγ]
    rfl
  S_on w hw φ hφ :=
    (forms_iff w (fun c => (B.I.S i).Lsh c.1 ((B.I.S i).rep c)) φ hφ).trans
      (valIn_iff R w _ _ (fun c y => (valIs R hS).dual w hw c.1 _ y) φ)
  B_on w hw hs v φ hφ :=
    (forms_iff w (fun c => (B.J.A i).ker c.1 ((B.I.S i).rep c) (B.pr v)) φ hφ).trans
      (valIn_iff R w _ _ (fun c y => valB_single R hS hw hs v c.1 _ y) φ)
  off_act w _ g p y := ⟨fun h => by
    have := woff_act R w g⁻¹ (g • p) _ h
    rwa [inv_smul_smul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this,
    woff_act R w g p y⟩
  S_off w hw φ hφ :=
    (forms_iff w (fun c => (B.I.S i).Lsh c.1 ((B.I.S i).rep c)) φ hφ).trans
      (valIn_iff R w _ (fun p => (woff R w p.1 : Set M.Val)) (fun c y => woff_pt R hw c.1 _ y) φ)
end GlobalTheory.LvT.Built.ValLat
end
end
section
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
theorem exists_coord : ∀ (D : D7) (u : D.what₂.Word) (B : Built.Dat D u) (i : ℕ) (sp : Split (B.J.A i) B.J.T) (M : PtModel B.ch i) (R : B.Real i sp M), i ≤ D.R.m → B.Sees → ∃ Co : M.Coord, Co.Ok ∧ R.ValIs Co :=
  fun _ _ _ _ _ _ R _ hS => ⟨coord R hS, coord_ok R hS, valIs R hS⟩
end GlobalTheory.LvT.Built.ValLat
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (u : D.what₂.Word) (B : Built.Dat D u) (i : ℕ) (sp : Split (B.J.A i) B.J.T) (M : PtModel B.ch i) (R : B.Real i sp M), i ≤ D.R.m → B.Sees → ∃ Co : M.Coord, Co.Ok ∧ R.ValIs Co := by
  first | exact @GlobalTheory.LvT.Built.ValLat.exists_coord | exact GlobalTheory.LvT.Built.ValLat.exists_coord | (intros; apply GlobalTheory.LvT.Built.ValLat.exists_coord <;> assumption)
