-- Prove2me | Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_InfiniteGroup
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_InfiniteGroup
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T09:19:29.378167+00:00
-- url     : https://prove2.me/theorems/c5f84423-8b99-4316-b1f6-a628a4478666
-- title:
--   Infinite Group
-- statement:
--   Definitions and structural lemmas for Infinite Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/InfiniteGroup.lean

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LvT.LevModel
open Formalism.BasicNotions Classical
def ratInt (q : ℕ) [Fact q.Prime] : Subring ℚ := (PadicInt.subring q).comap (Rat.castHom ℚ_[q])
lemma mem_ratInt {q : ℕ} [Fact q.Prime] (x : ℚ) : x ∈ ratInt q ↔ ‖(x : ℚ_[q])‖ ≤ 1 := by
  exact Iff.rfl
def toZp (q : ℕ) [Fact q.Prime] : ratInt q →+* ℤ_[q] :=
  ((Rat.castHom ℚ_[q]).comp (ratInt q).subtype).codRestrict (PadicInt.subring q) (fun x => x.2)
lemma toZp_coe {q : ℕ} [Fact q.Prime] (x : ratInt q) : ((toZp q x : ℤ_[q]) : ℚ_[q]) = ((x : ℚ) : ℚ_[q]) := rfl
def ratLoc (q : ℕ) [hq : Fact q.Prime] (F : Type) [Field F] [Fintype F] (hF : Fintype.card F = q) : LocF q F where
  K := ℚ
  O := ratInt q
  frac x := by
    rw [mem_ratInt, mem_ratInt]
    by_cases h : ‖(x : ℚ_[q])‖ ≤ 1
    · exact Or.inl h
    · right
      push_cast
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))
  q_ne := by exact_mod_cast hq.out.ne_zero
  sep x hx := by
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
    have hx' : (x : ℚ_[q]) ≠ 0 := by exact_mod_cast hx
    have hn : ‖((x * (q : ℚ) ^ (-(x : ℚ_[q]).valuation) : ℚ) : ℚ_[q])‖ = 1 := by
      push_cast
      rw [norm_mul, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation hx', neg_neg,
        ← zpow_add₀ (by exact_mod_cast hq.out.ne_zero)]
      simp
    refine ⟨(x : ℚ_[q]).valuation, x * (q : ℚ) ^ (-(x : ℚ_[q]).valuation), ?_, ?_, ?_⟩
    · rw [mem_ratInt, hn]
    · rw [mem_ratInt, Rat.cast_inv, norm_inv, hn]; simp
    · rw [zpow_neg]; field_simp
  res := (ZMod.ringEquivOfPrime F hq.out hF).toRingHom.comp ((PadicInt.toZMod (p := q)).comp (toZp q))
  res_surj := by
    intro a
    obtain ⟨b, rfl⟩ := (ZMod.ringEquivOfPrime F hq.out hF).surjective a
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective b
    exact ⟨n, by simp⟩
  res_ker x := by
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
    have h1 : ((ZMod.ringEquivOfPrime F hq.out hF).toRingHom.comp ((PadicInt.toZMod (p := q)).comp (toZp q))) x = 0 ↔
        toZp q x ∈ RingHom.ker (PadicInt.toZMod (p := q)) := by
      simp [RingHom.mem_ker]
    rw [h1, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      have h2 : ((x : ℚ) : ℚ_[q]) = (q : ℚ_[q]) * (c : ℚ_[q]) := by
        rw [← toZp_coe, hc]; simp
      refine ⟨⟨(x : ℚ) / q, ?_⟩, by field_simp⟩
      rw [mem_ratInt]
      have hq1 : (q : ℚ_[q]) ≠ 0 := by exact_mod_cast hq.out.ne_zero
      push_cast
      rw [h2, mul_div_cancel_left₀ _ hq1]
      exact c.2
    · rintro ⟨y, hy⟩
      refine ⟨toZp q y, ?_⟩
      apply Subtype.ext
      rw [toZp_coe, hy]; simp [toZp_coe]
section Pairs
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
lemma mem_std (x : Fin n → Lc.K) : x ∈ Lc.std n ↔ ∀ a, x a ∈ Lc.O := by
  simp only [LocF.std, Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.mem_one]
  refine forall_congr' fun a => ⟨?_, fun h => ⟨⟨x a, h⟩, rfl⟩⟩
  rintro ⟨y, hy⟩
  rw [← hy]
  exact y.2
def stdPair (Lc : LocF q F) (a : Fin n) : LocF.PP Lc n :=
  ⟨⟨Lc.std n, fun x => if h : x ∈ Lc.std n then Lc.res ⟨x a, (mem_std x).1 h a⟩ else 0⟩,
   { lat := ⟨1, fun x => by simp⟩
     add := fun x hx y hy => by
       dsimp only at hx hy ⊢
       rw [dif_pos hx, dif_pos hy, dif_pos ((Lc.std n).add_mem hx hy), ← map_add]; rfl
     smul := fun c x hx => by
       dsimp only at hx ⊢
       rw [dif_pos hx, dif_pos ((Lc.std n).smul_mem c hx), ← map_mul]; rfl
     off := fun x hx => dif_neg hx
     ne := by
       have h : (fun _ => 1 : Fin n → Lc.K) ∈ Lc.std n := (mem_std _).2 fun _ => Lc.O.one_mem
       refine ⟨fun _ => 1, ?_⟩
       dsimp only
       rw [dif_pos h]
       exact (map_one Lc.res).trans_ne one_ne_zero }⟩
def mvO (g : GL (Fin n) Lc.K) : (Fin n → Lc.K) →ₗ[Lc.O] (Fin n → Lc.K) :=
  (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) Lc.K)).restrictScalars Lc.O
lemma inv_mv (g : GL (Fin n) Lc.K) (x : Fin n → Lc.K) :
    mvO g⁻¹ (Matrix.mulVec (g : Matrix (Fin n) (Fin n) Lc.K) x) = x := by
  show Matrix.mulVec ((g⁻¹ : GL (Fin n) Lc.K) : Matrix (Fin n) (Fin n) Lc.K)
    (Matrix.mulVec (g : Matrix (Fin n) (Fin n) Lc.K) x) = x
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
def actPP (g : GL (Fin n) Lc.K) (p : LocF.PP Lc n) : LocF.PP Lc n :=
  ⟨⟨p.1.L.comap (mvO g⁻¹), fun x => p.1.f (mvO g⁻¹ x)⟩,
   { lat := by
       obtain ⟨h, hh⟩ := p.2.lat
       refine ⟨g * h, fun x => ?_⟩
       rw [← hh x, Units.val_mul, ← Matrix.mulVec_mulVec]
       show mvO g⁻¹ _ ∈ p.1.L ↔ _
       rw [inv_mv]
     add := fun x hx y hy => by
       show p.1.f (mvO g⁻¹ (x + y)) = _
       rw [map_add]; exact p.2.add _ hx _ hy
     smul := fun c x hx => by
       show p.1.f (mvO g⁻¹ (c • x)) = _
       rw [map_smul]; exact p.2.smul c _ hx
     off := fun x hx => p.2.off _ hx
     ne := by
       obtain ⟨x, hx⟩ := p.2.ne
       refine ⟨Matrix.mulVec (g : Matrix (Fin n) (Fin n) Lc.K) x, ?_⟩
       show p.1.f (mvO g⁻¹ _) ≠ 0
       rwa [inv_mv] }⟩
def dq (Lc : LocF q F) (a : Fin n) : GL (Fin n) Lc.K :=
  diagGL Lc.K n fun b => if b = a then (Units.mk0 (q : Lc.K) Lc.q_ne)⁻¹ else 1
end Pairs
variable {D : D7} {u : D.what₂.Word}
def emptyModel (X : Ch D u) (i : ℕ) [IsEmpty (X.C.cls i)] : PtModel X i :=
  haveI : Fact X.A.T.Prime := ⟨X.A.T_prime⟩
  { Lc := fun v => ratLoc X.A.T (X.A.Fv v) (X.A.card_Fv v)
    G := PUnit
    Z := PEmpty
    actP := { smul := fun _ p => p, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    loc := fun _ => 1
    smul_fst := fun _ p => p.1.elim
    smul_snd := fun _ p => p.1.elim
    rep := fun c => isEmptyElim c
    rep_surj := fun p => p.1.elim
    rep_inj := fun c => isEmptyElim c
    card_stab := fun c => isEmptyElim c
    Val := ⊥
    act := 1
    H := 0
    H_act := fun _ _ _ => rfl
    H_pos := fun y hy => absurd (Subsingleton.elim y 0) hy
    H_symm := fun _ _ => by simp
    ipV_eq := fun c => isEmptyElim c
    mem_Fi := fun φ => ⟨fun _ c => isEmptyElim c, fun _ => by rw [Subsingleton.elim φ 0]; exact zero_mem _⟩
    piL := fun _ c => isEmptyElim c
    piL_add := fun _ c => isEmptyElim c
    piL_smul := fun _ c => isEmptyElim c
    piL_surj := fun _ c => isEmptyElim c
    piL_f := fun _ c => isEmptyElim c
    piK := fun _ c => isEmptyElim c
    piK_add := fun _ c => isEmptyElim c
    piK_smul := fun _ c => isEmptyElim c
    piK_surj := fun _ c => isEmptyElim c
    piK_te := fun _ c => isEmptyElim c
    up_eq := fun _ c => isEmptyElim c
    dn_eq := fun _ c => isEmptyElim c
    dil_eq := fun _ c => isEmptyElim c }
end GlobalTheory.LvT.LevModel


