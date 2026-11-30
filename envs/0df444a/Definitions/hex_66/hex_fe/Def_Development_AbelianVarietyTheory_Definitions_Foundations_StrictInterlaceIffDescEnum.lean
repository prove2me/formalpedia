-- Prove2me | Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:04:17.557054+00:00
-- url     : https://prove2.me/theorems/66fe173d-a967-4dc2-90ba-c3a274db9d4b
-- title:
--   Strict Interlace Iff Desc Enum
-- statement:
--   Definitions and structural lemmas for Strict Interlace Iff Desc Enum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
def entries (S : SPar) : Finset ℚ := S.image Prod.fst
def IsRegular (S : SPar) : Prop := ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x.2 = y.2
instance (S : SPar) : Decidable (IsRegular S) := by unfold IsRegular; infer_instance
def ofSign (E : Finset ℚ) (sg : ℚ → Bool) : SPar := E.image fun x => (x, sg x)
def plus (E : Finset ℚ) : SPar := E.image fun x => (x, true)
def sign (S : SPar) (x : ℚ) : Bool := decide ((x, true) ∈ S)
def nPlus (S : SPar) : ℕ := (S.filter fun x => x.2 = true).card
def nMinus (S : SPar) : ℕ := (S.filter fun x => x.2 = false).card
def signature (S : SPar) : ℕ × ℕ := (nPlus S, nMinus S)
def InCoset (h : ℚ) (E : Finset ℚ) : Prop := ∀ x ∈ E, ∃ z : ℤ, x = h + z
def IsHC (n : ℕ) (S : SPar) : Prop := IsRegular S ∧ S.card = n ∧ InCoset (((n : ℚ) - 1) / 2) (entries S)
def shift (h : ℚ) (S : SPar) : SPar := S.image fun x => (x.1 + h, x.2)
def negate (S : SPar) : SPar := S.image fun x => (-x.1, x.2)
def flip (S : SPar) : SPar := S.image fun x => (x.1, !x.2)
theorem mem_entries {S : SPar} {x : ℚ} : x ∈ entries S ↔ ∃ s, (x, s) ∈ S := by
  simp [entries]
theorem fst_mem_entries {S : SPar} {x : ℚ × Bool} (h : x ∈ S) : x.1 ∈ entries S := mem_image_of_mem _ h
theorem mem_ofSign {E : Finset ℚ} {sg : ℚ → Bool} {x : ℚ × Bool} : x ∈ ofSign E sg ↔ x.1 ∈ E ∧ x.2 = sg x.1 := by
  obtain ⟨a, s⟩ := x
  simp only [ofSign, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨y, hy, rfl, rfl⟩; exact ⟨hy, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨a, h, rfl, rfl⟩
@[simp] theorem mem_plus {E : Finset ℚ} {x : ℚ × Bool} : x ∈ plus E ↔ x.1 ∈ E ∧ x.2 = true :=
  mem_ofSign (sg := fun _ => true)
theorem mem_shift {h : ℚ} {S : SPar} {x : ℚ × Bool} : x ∈ shift h S ↔ (x.1 - h, x.2) ∈ S := by
  simp only [shift, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro hx; exact ⟨_, hx, by simp⟩
@[simp] theorem shift_zero (S : SPar) : shift 0 S = S := by
  ext x; simp [mem_shift]
@[simp] theorem entries_union (S T : SPar) : entries (S ∪ T) = entries S ∪ entries T := image_union _ _
@[simp] theorem entries_ofSign (E : Finset ℚ) (sg : ℚ → Bool) : entries (ofSign E sg) = E := by
  ext x; simp [mem_entries, mem_ofSign]
@[simp] theorem entries_plus (E : Finset ℚ) : entries (plus E) = E := entries_ofSign E fun _ => true
@[simp] theorem plus_empty : plus ∅ = ∅ := rfl
theorem isRegular_ofSign (E : Finset ℚ) (sg : ℚ → Bool) : IsRegular (ofSign E sg) := by
  intro x hx y hy h
  rw [(mem_ofSign.1 hx).2, (mem_ofSign.1 hy).2, h]
theorem isRegular_plus (E : Finset ℚ) : IsRegular (plus E) := isRegular_ofSign E fun _ => true
theorem IsRegular.card_entries {S : SPar} (h : IsRegular S) : (entries S).card = S.card :=
  card_image_of_injOn fun x hx y hy e => Prod.ext e (h x hx y hy e)
theorem IsRegular.union {S T : SPar} (hS : IsRegular S) (hT : IsRegular T) (h : Disjoint (entries S) (entries T)) :
    IsRegular (S ∪ T) := by
  intro x hx y hy e
  rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
  · exact hS x hx y hy e
  · exact absurd (e ▸ fst_mem_entries hy) (disjoint_left.1 h (fst_mem_entries hx))
  · exact absurd (e ▸ fst_mem_entries hx) (disjoint_left.1 h (fst_mem_entries hy))
  · exact hT x hx y hy e
theorem nPlus_add_nMinus (S : SPar) : nPlus S + nMinus S = S.card := by
  unfold nPlus nMinus
  rw [← card_filter_add_card_filter_not (s := S) (fun x => x.2 = true)]
  simp
@[simp] theorem nMinus_plus (E : Finset ℚ) : nMinus (plus E) = 0 := by
  simp only [nMinus, card_eq_zero, filter_eq_empty_iff, mem_plus]
  rintro x ⟨-, h⟩; simp [h]
@[simp] theorem nPlus_plus (E : Finset ℚ) : nPlus (plus E) = E.card := by
  have := nPlus_add_nMinus (plus E)
  rw [nMinus_plus, ← (isRegular_plus E).card_entries, entries_plus] at this
  exact this
def descList (E : Finset ℚ) : List ℚ := E.sort (· ≥ ·)
def descEnum {n : ℕ} (E : Finset ℚ) (h : E.card = n) : Fin n → ℚ := fun i => E.orderEmbOfFin h i.rev
def highestWeight {n : ℕ} (E : Finset ℚ) (h : E.card = n) : Fin n → ℚ :=
  fun i => descEnum E h i - (((n : ℚ) - 1) / 2 - ((i : ℕ) : ℚ))
@[simp] theorem mem_descList {E : Finset ℚ} {x : ℚ} : x ∈ descList E ↔ x ∈ E := mem_sort _
theorem pairwise_descList (E : Finset ℚ) : (descList E).Pairwise (· > ·) := (sortedGT_sort E).pairwise
theorem descEnum_unique {n : ℕ} {E : Finset ℚ} (h : E.card = n) {f : Fin n → ℚ} (hf : StrictAnti f) (hm : ∀ i, f i ∈ E) :
    descEnum E h = f := by
  have := orderEmbOfFin_unique h (f := fun i => f i.rev) (fun i => hm _) fun a b hab => hf (Fin.rev_lt_rev.2 hab)
  funext i
  simp only [descEnum, ← this, Fin.rev_rev]
def ncDists (S : SPar) : Finset ℚ := ((S ×ˢ S).filter fun x => x.1.2 ≠ x.2.2).image fun x => |x.1.1 - x.2.1|
def ncGap (S : SPar) : WithTop ℚ := (ncDists S).min
theorem mem_ncDists {S : SPar} {d : ℚ} : d ∈ ncDists S ↔ ∃ x ∈ S, ∃ y ∈ S, x.2 ≠ y.2 ∧ |x.1 - y.1| = d := by
  simp only [ncDists, mem_image, mem_filter, mem_product]
  constructor
  · rintro ⟨x, ⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨_, h1, _, h2, h3, h4⟩
  · rintro ⟨x, h1, y, h2, h3, h4⟩; exact ⟨(x, y), ⟨⟨h1, h2⟩, h3⟩, h4⟩
theorem ncGap_eq_top_iff {S : SPar} : ncGap S = ⊤ ↔ ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 := by
  rw [ncGap, Finset.min_eq_top, eq_empty_iff_forall_notMem]
  simp only [mem_ncDists]
  exact ⟨fun H x hx y hy => by_contra fun hs => H _ ⟨x, hx, y, hy, hs, rfl⟩,
    by rintro H _ ⟨x, hx, y, hy, hs, -⟩; exact hs (H x hx y hy)⟩
@[simp] theorem ncGap_plus (E : Finset ℚ) : ncGap (plus E) = ⊤ :=
  ncGap_eq_top_iff.2 fun _ hx _ hy => by rw [(mem_plus.1 hx).2, (mem_plus.1 hy).2]
@[simp] theorem card_block (c : ℚ) (t : ℕ) : (TPar.block c t).card = t := by
  rw [TPar.block, card_image_of_injective, card_range]
  intro a b h
  have : (a : ℚ) = b := by simp only at h; linarith
  exact_mod_cast this
def FarFrom (c d : ℚ) (S : SPar) : Prop := ∀ x ∈ entries S, d ≤ |x - c|
instance (c d : ℚ) (S : SPar) : Decidable (FarFrom c d S) := by unfold FarFrom; infer_instance
def liftPlus (c : ℚ) (t : ℕ) (S : SPar) : SPar :=
  (S.image fun x => (x.1, if x.1 < c then !x.2 else x.2)) ∪ plus (TPar.block c t)
def liftMinus (c : ℚ) (t : ℕ) (S : SPar) : SPar :=
  (S.image fun x => (x.1, if c < x.1 then !x.2 else x.2)) ∪ plus (TPar.block c t)
inductive Orientation

  | pos

  | neg
  deriving DecidableEq
def lift : Orientation → ℚ → ℕ → SPar → SPar
  | .pos => liftPlus
  | .neg => liftMinus
theorem IsRegular.lift {S : SPar} (hS : IsRegular S) (o : Orientation) {c : ℚ} {t : ℕ}
    (h : Disjoint (entries S) (TPar.block c t)) : IsRegular (lift o c t S) := by
  have key : ∀ (P : ℚ → Prop) [DecidablePred P],
      IsRegular ((S.image fun y => (y.1, if P y.1 then !y.2 else y.2)) ∪ plus (TPar.block c t)) := by
    intro P _
    refine IsRegular.union ?_ (isRegular_plus _) ?_
    · intro x hx y hy e
      obtain ⟨x, hx', rfl⟩ := mem_image.1 hx
      obtain ⟨y, hy', rfl⟩ := mem_image.1 hy
      have e' : x.1 = y.1 := e
      simp only [e', hS x hx' y hy' e']
    · rw [entries_plus, entries, image_image]; exact h
  cases o
  · exact key fun y => y < c
  · exact key fun y => c < y
def ofIx {p q : ℕ} (lam : Ix p q → ℚ) : SPar := univ.image fun a => (lam a, a.isLeft)
def Adjacent (E : Finset ℚ) (x y : ℚ) : Prop := x ∈ E ∧ y ∈ E ∧ y < x ∧ ∀ z ∈ E, ¬ (y < z ∧ z < x)
theorem isChain_descList_iff {E : Finset ℚ} {R : ℚ → ℚ → Prop} :
    (descList E).IsChain R ↔ ∀ x ∈ E, ∀ y ∈ E, y < x → (∀ z ∈ E, ¬ (y < z ∧ z < x)) → R x y := by
  have hp := List.pairwise_iff_getElem.1 (pairwise_descList E)
  rw [List.isChain_iff_getElem]
  constructor
  · intro H x hx y hy hxy hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (mem_descList.2 hx)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (mem_descList.2 hy)
    rcases lt_trichotomy j (i + 1) with h | h | h
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact absurd (hp j i hj hi h) (not_lt.2 hxy.le)
      · subst h; exact absurd hxy (lt_irrefl _)
    · subst h; exact H i hj
    · exact absurd ⟨hp (i + 1) j (by omega) hj h, hp i (i + 1) hi (by omega) (by omega)⟩
        (hz _ (mem_descList.1 (List.getElem_mem _)))
  · intro H i hi
    refine H _ (mem_descList.1 (List.getElem_mem _)) _ (mem_descList.1 (List.getElem_mem _))
      (hp i (i + 1) (by omega) hi (by omega)) ?_
    rintro z hz ⟨h1, h2⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (mem_descList.2 hz)
    rcases lt_trichotomy k i with h | h | h
    · exact absurd (hp k i hk (by omega) h) (not_lt.2 h2.le)
    · subst h; exact absurd h2 (lt_irrefl _)
    · rcases (Nat.succ_le_of_lt h).eq_or_lt with h | h
      · subst h; exact absurd h1 (lt_irrefl _)
      · exact absurd (hp (i + 1) k hi hk h) (not_lt.2 h1.le)
inductive Letter

  | plus

  | minus

  | circPlus

  | circMinus
  deriving DecidableEq
instance : Fintype Letter := ⟨{.plus, .minus, .circPlus, .circMinus}, fun x => by cases x <;> simp⟩
def hePairs : List (Letter × Letter) :=
  [(.circPlus, .plus), (.plus, .circPlus), (.minus, .circMinus), (.circMinus, .minus),
    (.plus, .minus), (.minus, .plus), (.circPlus, .circMinus), (.circMinus, .circPlus)]
def HePair (a b : Letter) : Prop := (a, b) ∈ hePairs
instance (a b : Letter) : Decidable (HePair a b) := by unfold HePair; infer_instance
def letter (S T : SPar) (x : ℚ) : Letter :=
  if x ∈ entries S then (if sign S x then .plus else .minus) else (if sign T x then .circPlus else .circMinus)
def word (S T : SPar) : List Letter := (descList (entries S ∪ entries T)).map (letter S T)
def HeInterlace (S T : SPar) : Prop :=
  IsRegular S ∧ IsRegular T ∧ Disjoint (entries S) (entries T) ∧ (word S T).IsChain HePair
theorem HePair.symm : ∀ {a b : Letter}, HePair a b → HePair b a := by decide
def Letter.swap : Letter → Letter
  | .plus => .minus
  | .minus => .plus
  | .circPlus => .circMinus
  | .circMinus => .circPlus
theorem heInterlace_iff {S T : SPar} : HeInterlace S T ↔
    IsRegular S ∧ IsRegular T ∧ Disjoint (entries S) (entries T) ∧
      ∀ x ∈ entries S ∪ entries T, ∀ y ∈ entries S ∪ entries T, y < x →
        (∀ z ∈ entries S ∪ entries T, ¬ (y < z ∧ z < x)) → HePair (letter S T x) (letter S T y) := by
  rw [HeInterlace, word, List.isChain_map, isChain_descList_iff]
instance (S T : SPar) : Decidable (HeInterlace S T) := decidable_of_iff _ heInterlace_iff.symm
def StrictInterlace (A B : Finset ℚ) : Prop :=
  ∃ (n : ℕ) (a : Fin (n + 1) → ℚ) (b : Fin n → ℚ), A = univ.image a ∧ B = univ.image b ∧
    ∀ i : Fin n, b i < a i.castSucc ∧ a i.succ < b i
theorem strictAnti_of_interlace {n : ℕ} {a : Fin (n + 1) → ℚ} {b : Fin n → ℚ}
    (h : ∀ i : Fin n, b i < a i.castSucc ∧ a i.succ < b i) : StrictAnti a ∧ StrictAnti b := by
  have ha : StrictAnti a := Fin.strictAnti_iff_succ_lt.2 fun i => (h i).2.trans (h i).1
  refine ⟨ha, fun i j hij => ?_⟩
  exact (h j).1.trans_le ((ha.antitone (show i.succ ≤ j.castSucc from hij)).trans (h i).2.le)
theorem strictInterlace_iff {A B : Finset ℚ} : StrictInterlace A B ↔
    Disjoint A B ∧ A.Nonempty ∧ (∀ y ∈ B, ∃ x ∈ A, y < x) ∧ (∀ y ∈ B, ∃ x ∈ A, x < y) ∧
      ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, y < x → (∀ z ∈ A ∪ B, ¬ (y < z ∧ z < x)) → (x ∈ A ↔ y ∉ A) := by
  constructor
  · rintro ⟨n, a, b, rfl, rfl, h⟩
    obtain ⟨ha, hb⟩ := strictAnti_of_interlace h
    have ma : ∀ i, a i ∈ univ.image a := fun i => mem_image_of_mem _ (mem_univ i)
    have mb : ∀ i, b i ∈ univ.image b := fun i => mem_image_of_mem _ (mem_univ i)
    have hd : Disjoint (univ.image a) (univ.image b) := by
      refine disjoint_left.2 fun x hx hy => ?_
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      obtain ⟨j, -, e⟩ := mem_image.1 hy
      rcases le_or_gt i j.castSucc with hij | hij
      · exact absurd ((h j).1.trans_le (ha.antitone hij)) (by rw [e]; exact lt_irrefl _)
      · exact absurd ((ha.antitone (show j.succ ≤ i from hij)).trans_lt (h j).2) (by rw [e]; exact lt_irrefl _)
    refine ⟨hd, ⟨_, ma 0⟩, ?_, ?_, ?_⟩
    · intro y hy; obtain ⟨j, -, rfl⟩ := mem_image.1 hy; exact ⟨_, ma _, (h j).1⟩
    · intro y hy; obtain ⟨j, -, rfl⟩ := mem_image.1 hy; exact ⟨_, ma _, (h j).2⟩
    · intro x hx y hy hxy hz
      constructor
      · intro hxa hya
        obtain ⟨i, -, rfl⟩ := mem_image.1 hxa
        obtain ⟨j, -, rfl⟩ := mem_image.1 hya
        have hij : i < j := ha.lt_iff_gt.1 hxy
        have hi : i.1 < n := by have := j.2; have : i.1 < j.1 := hij; omega
        exact hz (b ⟨i.1, hi⟩) (mem_union_right _ (mb _))
          ⟨(ha.antitone (show (⟨i.1, hi⟩ : Fin n).succ ≤ j from hij)).trans_lt (h _).2, (h ⟨i.1, hi⟩).1⟩
      · intro hya
        by_contra hxa
        obtain ⟨i, -, rfl⟩ := mem_image.1 ((mem_union.1 hx).resolve_left hxa)
        obtain ⟨j, -, rfl⟩ := mem_image.1 ((mem_union.1 hy).resolve_left hya)
        have hij : i < j := hb.lt_iff_gt.1 hxy
        exact hz (a i.succ) (mem_union_left _ (ma _))
          ⟨(h j).1.trans_le (ha.antitone (show i.succ ≤ j.castSucc from hij)), (h i).2⟩
  · rintro ⟨hd, ⟨x0, hx0⟩, htop, hbot, hadj⟩
    have hc := List.isChain_iff_getElem.1 ((isChain_descList_iff (R := fun x y => x ∈ A ↔ y ∉ A)).2 hadj)
    have hp := List.pairwise_iff_getElem.1 (pairwise_descList (A ∪ B))
    have hm : ∀ x, x ∈ A ∪ B ↔ ∃ i, ∃ h : i < (descList (A ∪ B)).length, (descList (A ∪ B))[i] = x :=
      fun x => by rw [← mem_descList, List.mem_iff_getElem]
    generalize descList (A ∪ B) = L at hc hp hm
    obtain ⟨i0, hi0, -⟩ := (hm x0).1 (mem_union_left _ hx0)
    have hin : ∀ i (h : i < L.length), L[i] ∉ A → L[i] ∈ B :=
      fun i h hA => (mem_union.1 ((hm _).2 ⟨i, h, rfl⟩)).resolve_left hA
    have h0 : L[0] ∈ A := by
      by_contra hA
      obtain ⟨x, hx, hlt⟩ := htop _ (hin 0 (by omega) hA)
      obtain ⟨i, hi, rfl⟩ := (hm x).1 (mem_union_left _ hx)
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact hA hx
      · exact absurd (hp 0 i (by omega) hi h) (not_lt.2 hlt.le)
    have hl : L[L.length - 1] ∈ A := by
      by_contra hA
      obtain ⟨x, hx, hlt⟩ := hbot _ (hin _ (by omega) hA)
      obtain ⟨i, hi, rfl⟩ := (hm x).1 (mem_union_left _ hx)
      rcases (show i ≤ L.length - 1 by omega).eq_or_lt with h | h
      · subst h; exact hA hx
      · exact absurd (hp i _ hi (by omega) h) (not_lt.2 hlt.le)
    have hpar : ∀ i (h : i < L.length), L[i] ∈ A ↔ i % 2 = 0 := by
      intro i
      induction i with
      | zero => intro _; simpa using h0
      | succ i ih =>
        intro h
        have h1 := hc i h
        have h2 := ih (by omega)
        constructor
        · intro h3; by_contra h4; exact (h1.1 (h2.2 (by omega))) h3
        · intro h3; by_contra h4; have := h2.1 (h1.2 h4); omega
    have hodd := (hpar _ (by omega)).1 hl
    refine ⟨L.length / 2, fun i => L[2 * i.1]'(by have := i.2; omega), fun i => L[2 * i.1 + 1]'(by have := i.2; omega),
      ?_, ?_, fun i => ⟨hp _ _ _ _ (by simp), hp _ _ _ _ (by simp; omega)⟩⟩
    · ext x
      simp only [mem_image, mem_univ, true_and]
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := (hm x).1 (mem_union_left _ hx)
        have := (hpar i hi).1 hx
        exact ⟨⟨i / 2, by omega⟩, by congr 1; simp only; omega⟩
      · rintro ⟨i, rfl⟩; exact (hpar _ _).2 (by omega)
    · ext x
      simp only [mem_image, mem_univ, true_and]
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := (hm x).1 (mem_union_right _ hx)
        have : ¬ i % 2 = 0 := fun h => disjoint_left.1 hd ((hpar i hi).2 h) hx
        exact ⟨⟨i / 2, by omega⟩, by congr 1; simp only; omega⟩
      · rintro ⟨i, rfl⟩; exact hin _ _ fun h => by have := (hpar _ _).1 h; omega
instance (A B : Finset ℚ) : Decidable (StrictInterlace A B) := decidable_of_iff _ strictInterlace_iff.symm
structure GridData where

  k : ℕ

  m : ℕ

  t : ℕ

  s : ℕ

  ga : ℕ

  v : ℕ → ℤ

  b : ℕ → ℤ

  e : ℕ → ℤ

  cen : ℕ → ℤ

  two_le_k : 2 ≤ k

  v_anti : ∀ i j, 2 ≤ i → i < j → j ≤ k → v j < v i

  b_mono : ∀ i j, 1 ≤ i → i < j → j ≤ m → b i < b j
namespace GridData
variable (G : GridData)
def r : ℕ := G.k + G.m - 1
def n : ℕ := G.r + 1
def bigN : ℕ := G.k + G.m * (G.t + G.s + 1)
def rankD (i j : ℕ) : ℕ := G.r + j * G.t + i * G.s
def rankP (i : ℕ) : ℕ := G.n + i * (G.s - 1)
def nTop : ℕ := G.n + G.m * (G.s - 1)
def rankX (j : ℕ) : ℕ := G.nTop + j * (G.t + 1)
def spreadBound (abelian₂ : ℚ) : ℚ := ((G.m : ℚ) + 1) * ((G.ga : ℚ) + 1) + abelian₂ + G.nTop
def a (i : ℕ) : ℚ := (G.v 2 : ℚ) + 1 / 2 + ((G.m : ℚ) + 1 - i) * G.ga
def vHalf (i : ℕ) : ℚ := (G.v i : ℚ) - 1 / 2
def mid (i : ℕ) : ℚ := (G.a (i - 1) + G.a i) / 2
def NearMid : Prop := ∀ i ∈ Icc 1 G.m, |(G.cen i : ℚ) - G.mid i| ≤ 1
instance : Decidable G.NearMid := by unfold NearMid; infer_instance
def cloud : Finset ℚ := (Icc 2 G.k).image fun i => (G.v i : ℚ)
def lows : Finset ℚ := (Icc 1 G.m).image fun l => -(G.b l : ℚ)
def cloudHalf : Finset ℚ := (Icc 2 G.k).image G.vHalf
def tops : Finset ℚ := (range (G.m + 1)).image G.a
def blockM (j : ℕ) : Finset ℚ := TPar.block (-(G.e j : ℚ)) G.t
def blockMPlus (j : ℕ) : Finset ℚ := TPar.block (-(G.e j : ℚ)) (G.t + 1)
def blockC (i : ℕ) : Finset ℚ := TPar.block (G.cen i : ℚ) G.s
def blockC' (i : ℕ) : Finset ℚ := TPar.block (G.cen i : ℚ) (G.s - 1)
def lam : SPar :=
  ((range (G.m + 1)).image fun i => (G.a i, decide (Even (G.m - i)))) ∪ plus G.cloudHalf
def parD0 : SPar :=
  plus G.cloud ∪ (Icc 1 G.m).image fun l => (-(G.b l : ℚ), decide (Even (l - 1)))
def parD (i j : ℕ) : SPar :=
  plus G.cloud ∪ ((Icc 1 G.m).image fun l => (-(G.b l : ℚ), decide (l ≤ j + 1 ∨ Even (l - j - 1)))) ∪
    plus ((Icc 1 j).biUnion G.blockM) ∪ plus ((Icc (G.m - i + 1) G.m).biUnion G.blockC)
def parPi (i : ℕ) : SPar :=
  ((range (G.m + 1)).image fun l => (G.a l, decide (G.m - i ≤ l ∨ Even (G.m - i - l)))) ∪ plus G.cloudHalf ∪
    plus ((Icc (G.m - i + 1) G.m).biUnion G.blockC')
def weightX (j : ℕ) : Finset ℚ :=
  entries G.lam ∪ (Icc 1 G.m).biUnion G.blockC' ∪ (Icc 1 j).biUnion G.blockMPlus
def parX (j : ℕ) : SPar := plus (G.weightX j)
variable {G}
variable (G)
variable {G}
variable (G)
def extend {n : ℕ} (d : ℕ) (f : Fin n → ℚ) (i : ℕ) : ℤ := if h : i - d < n then ⌊f ⟨i - d, h⟩⌋ else 0
theorem extend_cast {n : ℕ} (d : ℕ) {f : Fin n → ℚ} (hf : ∀ i, ∃ z : ℤ, f i = z) (i : Fin n) :
    (extend d f (i.1 + d) : ℚ) = f i := by
  obtain ⟨z, hz⟩ := hf i
  simp [extend, hz]
def ofHCParam {R : Ranks} (P : HCParam R) (s ga : ℕ) (cen : ℕ → ℤ) : GridData where
  k := R.k
  m := R.m
  t := R.t
  s := s
  ga := ga
  v := extend 2 P.v
  b := extend 1 P.b
  e := extend 1 P.e
  cen := cen
  two_le_k := by have := R.m_add_three_le_k; omega
  v_anti := by
    intro i j hi hij hj
    have hs : ∀ (a : ℕ) (h : a + 1 < R.k - 1), P.v ⟨a + 1, h⟩ < P.v ⟨a, by omega⟩ :=
      fun a h => (P.u_gt_v ⟨a + 1, h⟩).trans (P.v_gt_u ⟨a, by omega⟩)
    have hA : ∀ (d a : ℕ) (h : a + d + 1 < R.k - 1), P.v ⟨a + d + 1, h⟩ < P.v ⟨a, by omega⟩ := by
      intro d
      induction d with
      | zero => exact hs
      | succ d ih => intro a h; exact (hs (a + d + 1) h).trans (ih a (by omega))
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h := hA d a (by omega)
    rw [← extend_cast 2 P.v_int, ← extend_cast 2 P.v_int] at h
    rw [show a + 2 + d + 1 = a + d + 1 + 2 by omega]
    exact_mod_cast h
  b_mono := by
    intro i j hi hij hj
    have hs : ∀ (a : ℕ) (h : a + 1 < R.m), P.b ⟨a, by omega⟩ < P.b ⟨a + 1, h⟩ := fun a h => by
      have h1 := P.gap_be ⟨a, by omega⟩
      have h2 := P.gap_eb ⟨a, by omega⟩ h
      have h3 : (0 : ℚ) ≤ R.t := by positivity
      linarith
    have hA : ∀ (d a : ℕ) (h : a + d + 1 < R.m), P.b ⟨a, by omega⟩ < P.b ⟨a + d + 1, h⟩ := by
      intro d
      induction d with
      | zero => exact hs
      | succ d ih => intro a h; exact (ih a (by omega)).trans (hs (a + d + 1) h)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h := hA d a (by omega)
    rw [← extend_cast 1 P.b_int, ← extend_cast 1 P.b_int] at h
    rw [show a + 1 + d + 1 = a + d + 1 + 1 by omega]
    exact_mod_cast h
end GridData
def exGrid : GridData where
  k := 4
  m := 2
  t := 3
  s := 3
  ga := 8
  v := fun i => 4 - i
  b := fun l => 6 * l - 5
  e := fun j => 6 * j - 2
  cen := fun i => 30 - 8 * i
  two_le_k := by norm_num
  v_anti := by intro i j _ _ _; omega
  b_mono := by intro i j _ _ _; omega
example : HeInterlace {(5, true), (3, false), (1, false)} {(5 / 2, false), (1 / 2, false)} ∧
    ¬ HeInterlace {(5, true), (3, false), (1, false)} {(5 / 2, false), (3 / 2, false)} := by decide +kernel
example : highestWeight (n := 2) {5 / 2, -1 / 2} (by decide +kernel) = ![2, 0] := by
  have h : descEnum (n := 2) {5 / 2, -1 / 2} (by decide +kernel) = ![5 / 2, -1 / 2] :=
    descEnum_unique _ (by decide +kernel) (by decide +kernel)
  funext i
  simp only [highestWeight, h]
  fin_cases i <;> norm_num
end GlobalTheory.SignedHC


