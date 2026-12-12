-- Prove2me | Definitions.hex_2e.hex_1e.Def_MTightCornerChenFocalResourceM
-- name    : MTightCornerChenFocalResourceM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:12:35.940745+00:00
-- url     : https://prove2.me/theorems/2e1e4d4c-75a3-5a50-925d-2498598a5848
-- title:
--   Matroid prophet module Submission.TightCorner.ChenFocalResourceM
-- statement:
--   Module `Submission.TightCorner.ChenFocalResourceM` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenFocalResourceM.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_c1.hex_bf.Def_MTightCornerChenFocalEvent
import Definitions.hex_7f.hex_35.Def_MTightCornerChenChoiceBatches
import Definitions.hex_9b.hex_c0.Def_MTightCornerChenResidualExcessM
import Definitions.hex_ed.hex_aa.Def_MTightCornerChenFocalCertificate

namespace TightCorner
open Set OAI.MatroidProphet OAI.MatroidProphet.Pivots

/-- Chen's pointwise resource charge on a listed slice, multiplicity version.
Every density choice in the pi-family `𝒮` of `chen_nominal_choice_first_stream`
(at the fixed `κ = kappa = 57`) yields, via the generic focal certificate, a
live pair `(r_S, R_S)` in the fixed family `Q`. All of these pairs share the
same generator count `J = Σ d_j`, the same class-1 count `j₀` and the same
class-5 count `z`, and there are at least `κ^J` distinct such pairs, so the
multiplicity resource lemma `chen_residual_resourceM_of_many` applies with the
reduced generator coefficient `mGen` and the multiplicity excess as the error
term. Returning the old-stream data `F, L` as parameters with their defining
equalities. -/
theorem chen_focal_resourceM {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = univ)
    (s : ChenDCTop n) (U Y : Finset (Fin n)) (hYU : Y ⊆ U) (hY : ∀ y ∈ Y, y ∉ M.closure ∅)
    (o : {i // i ∉ U} → ChenDCSeed) (b : Fin U.card → ChenDCSeed)
    (D C T : ℕ → Set (Fin n)) (h : ℕ) (ε : Fin 2)
    (hD : D h ⊆ (recordDMask (chenFocalSeed s U o b) ∩ U : Finset (Fin n)))
    (hAvoid : ∀ x ∈ Y, x ∈ recordDMask (chenFocalSeed s U o b) ∪
        recordCMask (chenFocalSeed s U o b) → x ∈ D h ∪ (recordCMask (chenFocalSeed s U o b) : Set (Fin n)))
    (F : ℤ → Set (Fin n)) (L : ParityWindow (activation h) ε → Set (Fin n))
    (hF : guardedPath M hE kappa D C h = F)
    (hL : (fun b : ParityWindow (activation h) ε => lowerCompetition M hE kappa D C T b.val.val h) = L)
    (credit : Finset (Fin n)) (hcredit : Refund M hE kappa D C T h Y
      (D h ∪ (recordCMask (chenFocalSeed s U o b) : Set (Fin n))) ε credit) :
    let a := activation h
    let label := groupLabel U
    let Yloc := Finset.univ.filter (fun i => label i ∈ Y)
    let Q := chenFixedRoleFamily M F L label Yloc
    let err := chenMultiplicityExcess Q (chenFocalRoleEvent b)
    let sigma := safeLayerStatistic M hE kappa D C T h (Y : Set (Fin n)) (D h) ε + credit.card
    let j₀ := natRank M (nominalPath M hE kappa D C h a)
    let z := nominalRankStatistic M hE kappa D C T h (Y : Set (Fin n)) (D h ∪ (recordCMask (chenFocalSeed s U o b) : Set (Fin n))) ε
    (sigma : ℝ) + (j₀ : ℝ) / 4 ≤ (K : ℝ) * z + (mGen : ℝ) * ((D h).ncard / (kappa : ℝ)) + err := by
  classical
  intro a label Yloc Q err sigma j₀ z
  have hU : D h ⊆ (U : Set (Fin n)) := fun x hx => (Finset.mem_inter.mp (hD hx)).2
  have hkappapos : 0 < kappa := by norm_num [kappa]
  -- The pi-family of density choices at `κ = kappa`.
  obtain ⟨B, 𝒮, h𝒮eq, hBbasis, hScard, hchoices⟩ :=
    chen_nominal_choice_first_stream M hE kappa hkappapos D C h
  let N := pathHorizon h
  let P := fun j : ℕ => guardedPath M hE kappa D C h (a + j)
  let d : Fin (N + 1) → ℕ := fun j =>
    natRank M (densityExpansion M hE kappa (D h) (P j.val)) -
      natRank M (densityPathPriorFlat M hE kappa (D h) P j.val)
  let J : ℕ := ∑ j : Fin (N + 1), d j
  -- For each choice, obtain its generator set, birth dates, and certificate pair.
  have hpair : ∀ S ∈ 𝒮, ∃ (G : Set (Fin n)) (τ : Fin n → ℕ)
      (r : Fin U.card → Fin 6) (R : Finset (Fin U.card)),
      G = {e | ∃ j : Fin (N + 1), e ∈ S j} ∧
      (∀ j (hj : j ≤ N), ↑(S ⟨j, Nat.lt_succ_of_le hj⟩) = {g | g ∈ G ∧ τ g = j}) ∧
      G ⊆ D h ∧ kappa * G.ncard ≤ (D h).ncard ∧ G.ncard = J ∧
      (∀ g ∈ G, τ g ≤ N) ∧
      ↑(S ⟨0, Nat.zero_lt_succ _⟩) = G ∩ densityExpansion M hE kappa (D h) (P 0) ∧
      (∀ j (hj1 : 1 ≤ j) (hj : j ≤ N),
        ↑(S ⟨j, Nat.lt_succ_of_le hj⟩) =
          G ∩ (densityExpansion M hE kappa (D h) (P j) \
            densityExpansion M hE kappa (D h) (P (j - 1)))) ∧
      (∀ i ∈ chenRoleGenerators r, label i ∈ D h) ∧
      (∀ i ∈ recordSixRoleAssignmentClass r 5, label i ∈ Y ∧ label i ∉ D h ∪ (recordCMask (chenFocalSeed s U o b) : Set (Fin n))) ∧
      (∀ i ∈ R, label i ∈ Y ∧ label i ∈ D h ∪ (recordCMask (chenFocalSeed s U o b) : Set (Fin n))) ∧
      (recordSixRoleAssignmentClass r 1).card = j₀ ∧
      (recordSixRoleAssignmentClass r 5).card = z ∧
      sigma ≤ kappa * (recordSixRoleAssignmentClass r 5).card + R.card ∧
      R ∈ Q r ∧
      (label '' ↑(chenRoleGenerators r) : Set (Fin n)) = G := by
    intro S hS
    obtain ⟨G, τ, hGdef, halloc, hGD, hGbudget, hGcard, hτle, hrec0, hrecj, hν, hτne1,
      hX, hIndep0, hret⟩ := hchoices S hS
    letI : Fintype G := Fintype.ofFinite G
    have hcert := chen_focal_certificate M hE kappa D C T h U Y hYU hY hU (D h) Subset.rfl ε
      (D h ∪ (recordCMask (chenFocalSeed s U o b) : Set (Fin n))) subset_union_left credit hcredit
      Subtype.val Subtype.val_injective
      (by rintro _ ⟨i, rfl⟩; exact hGD i.property)
      (by
        rw [Set.fintypeCard_eq_ncard]
        exact hGbudget)
      (fun i => τ i.val) hτne1 hIndep0 hν hX hret
    -- Data projections of the certificate existential (term mode).
    set r' := Exists.choose hcert with hr'
    set R' := Exists.choose (Exists.choose_spec hcert) with hR'def
    have hspec := Exists.choose_spec (Exists.choose_spec hcert)
    refine ⟨G, τ, r', R', hGdef, halloc, hGD, hGbudget, hGcard, hτle, hrec0, hrecj,
      hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
    · have hR' := hspec.1
      -- Q is definitionally the family with F, L unfolded; `rw [hF, hL] at hR'` fails
      -- under the Exists.choose motive, so use `Eq` transport via congrArg on the family.
      have hQeq : Q = chenFixedRoleFamily M (guardedPath M hE kappa D C h)
          (fun b : ParityWindow (activation h) ε => lowerCompetition M hE kappa D C T b.val.val h)
          (groupLabel U) (Finset.univ.filter (fun i => groupLabel U i ∈ Y)) := by
        show chenFixedRoleFamily M F L (groupLabel U)
            (Finset.univ.filter (fun i => groupLabel U i ∈ Y)) = _
        rw [← hF, ← hL]
      rw [hQeq]
      exact hR'
    · have himg' := hspec.2.2.2.2.2.2.2.2.2
      rw [himg']
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact i.property
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
  choose G τ r R hGdef halloc hGD hGbudget hGcard hτle hrec0 hrecj hgen hw hres
    hactivation hwcard hsafeS hRQ himg using hpair
  -- Injectivity of `label = groupLabel U`.
  have hlabelinj : Function.Injective (groupLabel U) := fun i j h =>
    U.equivFin.symm.injective (Subtype.ext h)
  -- Generator count of each pair equals `J`.
  have hgenCount : ∀ S (hS : S ∈ 𝒮), genCount (r S hS) = J := by
    intro S hS
    rw [genCount_eq_chenRoleGenerators_card]
    have h1 : ((chenRoleGenerators (r S hS) : Finset (Fin U.card)) : Set (Fin U.card)).ncard =
        (chenRoleGenerators (r S hS)).card := Set.ncard_coe_finset _
    have h2 : (groupLabel U '' ↑(chenRoleGenerators (r S hS))).ncard =
        (↑(chenRoleGenerators (r S hS)) : Set (Fin U.card)).ncard :=
      Set.ncard_image_of_injective _ hlabelinj
    rw [← h1, ← h2, himg S hS]
    exact hGcard S hS
  -- The finset of pairs over the focal index set.
  let Pset : Finset ((Fin U.card → Fin 6) × Finset (Fin U.card)) :=
    𝒮.image (fun S => if hS : S ∈ 𝒮 then (r S hS, R S hS) else (fun _ => 0, ∅))
  -- Each pair is live.
  have hlive : ∀ q ∈ Pset, q ∈ chenLivePairs Q (chenFocalRoleEvent b) := by
    intro q hq
    obtain ⟨S, hS, hq⟩ := Finset.mem_image.mp hq
    rw [dif_pos hS] at hq
    obtain ⟨rS, RS⟩ := q
    simp only [Prod.mk.injEq] at hq
    rw [mem_chenLivePairs, ← hq.1, ← hq.2]
    refine ⟨hRQ S hS, ?_⟩
    have hrole : chenFocalRoleEvent b (r S hS) (R S hS) :=
      chenFocalRoleEvent_of_masks s U o b (r S hS) (R S hS)
        (fun i hi => (Finset.mem_inter.mp (hD (hgen S hS i hi))).1)
        (fun i hi hmask => (hw S hS i hi).2 (hAvoid _ (hw S hS i hi).1 hmask))
        (fun i hi => by
          rcases (hres S hS i hi).2 with hd | hc
          · exact Finset.mem_union_left _ (Finset.mem_inter.mp (hD hd)).1
          · exact Finset.mem_union_right _ hc)
    exact hrole
  have hkey : ∀ q ∈ Pset, ∀ S (hS : S ∈ 𝒮), q = (r S hS, R S hS) →
      genCount q.1 = J ∧ (recordSixRoleAssignmentClass q.1 1).card = j₀ ∧
      (recordSixRoleAssignmentClass q.1 5).card = z ∧
      (sigma : ℝ) ≤ (kappa : ℝ) * (recordSixRoleAssignmentClass q.1 5).card + q.2.card := by
    intro q _ S hS hq
    rw [hq]
    refine ⟨hgenCount S hS, hactivation S hS, hwcard S hS, ?_⟩
    exact_mod_cast hsafeS S hS
  -- `S ↦ pair` is injective on `𝒮`.
  have hinj : Set.InjOn (fun S => if hS : S ∈ 𝒮 then (r S hS, R S hS) else (fun _ => 0, ∅)) 𝒮 := by
    intro S hS S' hS' hpair
    simp only [dif_pos hS, dif_pos hS', Prod.fst] at hpair
    have hr : r S hS = r S' hS' := by
      have h1 := congrArg Prod.fst hpair
      have e1 : (if hS : S ∈ 𝒮 then (r S hS, R S hS) else (fun _ => 0, ∅)) = (r S hS, R S hS) :=
        dif_pos hS
      have e2 : (if hS : S' ∈ 𝒮 then (r S' hS, R S' hS) else (fun _ => 0, ∅)) = (r S' hS', R S' hS') :=
        dif_pos hS'
      rw [e1, e2] at h1
      exact h1
    have hGeq : G S hS = G S' hS' := by
      rw [← himg S hS, ← himg S' hS', hr]
    -- Recover `S` from slices of `G S`.
    have hsliceS : ∀ j : Fin (N + 1),
        (↑(S j) : Set (Fin n)) =
          if j.val = 0 then G S hS ∩ densityExpansion M hE kappa (D h) (P 0)
          else G S hS ∩ (densityExpansion M hE kappa (D h) (P j.val) \
            densityExpansion M hE kappa (D h) (P (j.val - 1))) := by
      intro j
      by_cases hj0 : j.val = 0
      · simp only [hj0, if_true]
        have : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj0
        rw [this]
        exact hrec0 S hS
      · have hj1 : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr hj0
        have hjN : j.val ≤ N := Nat.lt_succ_iff.mp j.isLt
        simp only [hj0, if_false]
        have hjeq : j = ⟨j.val, Nat.lt_succ_of_le hjN⟩ := Fin.eta j _
        rw [hjeq]
        exact hrecj S hS j.val hj1 hjN
    have hsliceS' : ∀ j : Fin (N + 1),
        (↑(S' j) : Set (Fin n)) =
          if j.val = 0 then G S' hS' ∩ densityExpansion M hE kappa (D h) (P 0)
          else G S' hS' ∩ (densityExpansion M hE kappa (D h) (P j.val) \
            densityExpansion M hE kappa (D h) (P (j.val - 1))) := by
      intro j
      by_cases hj0 : j.val = 0
      · simp only [hj0, if_true]
        have : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj0
        rw [this]
        exact hrec0 S' hS'
      · have hj1 : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr hj0
        have hjN : j.val ≤ N := Nat.lt_succ_iff.mp j.isLt
        simp only [hj0, if_false]
        have hjeq : j = ⟨j.val, Nat.lt_succ_of_le hjN⟩ := Fin.eta j _
        rw [hjeq]
        exact hrecj S' hS' j.val hj1 hjN
    funext j
    apply Finset.ext
    intro x
    have h := congrArg (fun T : Set (Fin n) => x ∈ T) (by rw [hsliceS j, hsliceS' j, hGeq] :
      (↑(S j) : Set (Fin n)) = ↑(S' j))
    simpa using h
  have hcardPset : kappa ^ J ≤ Pset.card := by
    have h1 : Pset.card = 𝒮.card := Finset.card_image_of_injOn hinj
    rw [h1]
    exact hScard
  -- Apply the multiplicity resource lemma.
  have hresM := chen_residual_resourceM_of_many (F := Q)
    (event := chenFocalRoleEvent b) Pset J j₀ z (sigma : ℝ)
    hlive
    (fun q hq => by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hq
      rw [dif_pos hS]
      exact hgenCount S hS)
    (fun q hq => by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hq
      rw [dif_pos hS]
      exact hactivation S hS)
    (fun q hq => by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hq
      rw [dif_pos hS]
      exact hwcard S hS)
    (fun q hq => by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hq
      rw [dif_pos hS]
      exact_mod_cast hsafeS S hS)
    hcardPset
  -- Charge the generator term.
  have hJb : (J : ℝ) ≤ (D h).ncard / (kappa : ℝ) := by
    apply (le_div_iff₀ (by norm_num [kappa] : 0 < (kappa : ℝ))).mpr
    rw [mul_comm]
    -- pick any S0 ∈ 𝒮; 𝒮 is nonempty since kappa^J ≥ 1 ≤ 𝒮.card
    have hne : 𝒮.Nonempty := by
      have hpos : 0 < 𝒮.card := lt_of_lt_of_le (Nat.pow_pos hkappapos) hScard
      exact Finset.card_pos.mp hpos
    obtain ⟨S0, hS0⟩ := hne
    have h := hGbudget S0 hS0
    rw [hGcard S0 hS0] at h
    exact_mod_cast h
  have hmGen : (0 : ℝ) ≤ (mGen : ℝ) := by exact_mod_cast mGen_pos.le
  have hcharge := mul_le_mul_of_nonneg_left hJb hmGen
  refine hresM.trans ?_
  show (K : ℝ) * z + (mGen : ℝ) * (J : ℝ) +
      chenMultiplicityExcess Q (chenFocalRoleEvent b) ≤ _
  exact add_le_add (add_le_add le_rfl hcharge) le_rfl

end TightCorner


