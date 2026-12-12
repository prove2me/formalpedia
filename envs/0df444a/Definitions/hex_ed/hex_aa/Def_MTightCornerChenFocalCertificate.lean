-- Prove2me | Definitions.hex_ed.hex_aa.Def_MTightCornerChenFocalCertificate
-- name    : MTightCornerChenFocalCertificate
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:11:43.071732+00:00
-- url     : https://prove2.me/theorems/edaaa807-91d5-5bc5-b07a-44721492f6d0
-- title:
--   Matroid prophet module Submission.TightCorner.ChenFocalCertificate
-- statement:
--   Module `Submission.TightCorner.ChenFocalCertificate` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenFocalCertificate.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_24.hex_b6.Def_MTightCornerChenRoleRealized
import Definitions.hex_4c.hex_69.Def_MTightCornerChenPhaseInstance
import Definitions.hex_f7.hex_bf.Def_MTightCornerChenPhaseWitnesses
import Definitions.hex_9d.hex_d7.Def_MTightCornerChenChronStreams

namespace TightCorner
open Set OAI.MatroidProphet OAI.MatroidProphet.Pivots

/-- Natural chronological choices for the actual nominal/guarded paths produce
an affine-family member on exactly the focal coordinates. This step is wholly
pointwise: it does not assert independence of the chosen roles and the masks. -/
theorem chen_focal_certificate {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = univ)
    (κ : ℕ) (D C T : ℕ → Set (Fin n)) (h : ℕ)
    (U Y : Finset (Fin n)) (hYU : Y ⊆ U) (hY : ∀ y ∈ Y, y ∉ M.closure ∅)
    (hDU : D h ⊆ U) (I : Set (Fin n)) (hI : I ⊆ D h) (ε : Fin 2)
    (O : Set (Fin n)) (hO : D h ⊆ O)
    (credit : Finset (Fin n)) (hcredit : Refund M hE κ D C T h Y O ε credit)
    {G : Type*} [Fintype G] (g : G → Fin n) (hg : Function.Injective g) (hG : range g ⊆ D h)
    (hbudget : κ * Fintype.card G ≤ (D h).ncard)
    (τ : G → ℕ) (hgap : ∀ i, τ i ≠ 1)
    (hA : M.Indep (g '' {i | τ i = 0}))
    (hν : ∀ i, activation h ≤ activation h + (τ i : ℤ) ∧ activation h + (τ i : ℤ) ≤ 0)
    (hX : ∀ k, nominalPath M hE κ D C h k = generatedPath M (guardedPath M hE κ D C h)
      g (fun i => activation h + τ i) k)
    (hfirst : ∀ i, Sum.inr i ∈ keptOccurrences M
      (blockLabel (fun k : IntWindow (activation h) => guardedPath M hE κ D C h k.val) g)
      (chenFirstTime (F := guardedPath M hE κ D C h) (a := activation h) g
        (fun i => activation h + τ i))) :
    let a := activation h
    let F := guardedPath M hE κ D C h
    let K := fun b : ParityWindow a ε => lowerCompetition M hE κ D C T b.val.val h
    let label := groupLabel U
    let Yloc := Finset.univ.filter (fun i => label i ∈ Y)
    ∃ (r : Fin U.card → Fin 6) (R : Finset (Fin U.card)),
      let J := chenRoleGenerators r
      let W := recordSixRoleAssignmentClass r 5
      R ∈ chenFixedRoleFamily M F K label Yloc r ∧
      (∀ i ∈ J, label i ∈ D h) ∧ (∀ i ∈ W, label i ∈ Y ∧ label i ∉ O) ∧
      (∀ i ∈ R, label i ∈ Y ∧ label i ∈ O) ∧
      Disjoint (recordSixRoleAssignmentClass r 1 ∪ recordSixRoleAssignmentClass r 3 ∪ W) R ∧
      κ * J.card ≤ (D h).ncard ∧
      (recordSixRoleAssignmentClass r 1).card = natRank M (nominalPath M hE κ D C h a) ∧
      W.card = nominalRankStatistic M hE κ D C T h (Y : Set (Fin n)) O ε ∧
      safeLayerStatistic M hE κ D C T h (Y : Set (Fin n)) I ε + credit.card ≤ κ * W.card + R.card ∧
      (label '' ↑(chenRoleGenerators r) : Set (Fin n)) = Set.range g := by
  classical
  intro a F K label Yloc
  let test := fun i => i ∈ Yloc
  have htest (i : Fin U.card) : test i ↔ label i ∈ Y := by simp [test, Yloc]
  let X := nominalPath M hE κ D C h
  obtain ⟨B, W, Z, β, hZY, hZO, hZcard, hZW, hW, hres, hsafe⟩ :=
    chen_phase_witnesses M hE κ D C T h Y O I hI ε credit hcredit
  obtain ⟨hkeepZ, hactivation, p₁, p₂, hp₁, hp₂, hmarks⟩ :=
    chen_phase_instance M hE κ D C T h Y hY O ε g τ hgap hA hν hX B W Z β hZW hW
  let lift (e : Fin n) (he : e ∈ U) : Fin U.card := U.equivFin ⟨e, he⟩
  have hlabel (e : Fin n) (he : e ∈ U) : label (lift e he) = e := by simp [label, lift, groupLabel]
  have hlabeli : Function.Injective label := fun i j h => U.equivFin.symm.injective (Subtype.ext h)
  let gi (i : G) := lift (g i) (hDU (hG (mem_range_self _)))
  let zi (j : Z) := lift j.val (hYU (hZY j.property))
  have hgi (i : G) : label (gi i) = g i := hlabel _ _
  have hzi (j : Z) : label (zi j) = j.val := hlabel _ _
  have hmov : Function.Injective (Sum.elim gi zi) := by
    rintro (i | j) (i' | j') he
    · exact congrArg Sum.inl (hg ((hgi i).symm.trans ((congrArg label he).trans (hgi i'))))
    · have he' : g i = j'.val := (hgi i).symm.trans ((congrArg label he).trans (hzi j'))
      exact (Set.disjoint_left.mp hZO j'.property (he' ▸ (show g i ∈ O from
        hO (hG (mem_range_self _))))).elim
    · have he' : g i' = j.val := (hgi i').symm.trans ((congrArg label he.symm).trans (hzi j))
      exact (Set.disjoint_left.mp hZO j.property (he' ▸ (show g i' ∈ O from
        hO (hG (mem_range_self _))))).elim
    · exact congrArg Sum.inr (Subtype.ext ((hzi j).symm.trans ((congrArg label he).trans (hzi j'))))
  let ei (i : Fin Y.card) := lift (groupLabel Y i) (hYU (groupLabel_mem Y i))
  have hei (i : Fin Y.card) : label (ei i) = groupLabel Y i := hlabel _ _
  have heinj : Function.Injective ei := fun i j he =>
    Y.equivFin.symm.injective (Subtype.ext ((hei i).symm.trans ((congrArg label he).trans (hei j))))
  let ix (i : {i // test i}) := Y.equivFin ⟨label i.val, (htest _).mp i.property⟩
  have hix (i : {i // test i}) : groupLabel Y (ix i) = label i.val := by simp [ix, groupLabel]
  have heix (i : {i // test i}) : ei (ix i) = i.val := hlabeli ((hei _).trans (hix i))
  let Q := integerResidual M X (groupLabel Y) a ε K (fun j : Z => j.val) β
  let R := Q.image ei
  have hR (i : Fin Y.card) : ei i ∈ R ↔ i ∈ Q := by
    constructor
    · intro hmem
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hmem
      exact heinj he ▸ hj
    · exact Finset.mem_image_of_mem _
  have hRY (i : Fin U.card) (hi : i ∈ R) : label i ∈ Y ∧ label i ∈ O := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [hei]
    exact ⟨groupLabel_mem Y _, hres j hj⟩
  have hRc : R.card = Q.card := Finset.card_image_of_injective _ heinj
  let ν := fun i : G => a + (τ i : ℤ)
  have hgap' (i : G) : ν i ≠ a + 1 := by have := hgap i; dsimp [ν]; omega
  have hGcomp : label ∘ gi = g := funext hgi
  have hZcomp : label ∘ zi = (fun j : Z => j.val) := funext hzi
  -- Express the original clock declarations using their focal-index maps.
  revert hfirst hkeepZ hactivation p₁ p₂ hp₁ hp₂ hmarks
  rw [← hGcomp, ← hZcomp]
  intro hfirst hkeepZ hactivation p₁ p₂ hp₁ hp₂ hmarks
  let t₂ := chenPhaseTime (F := F) (K := K) (label ∘ gi) (label ∘ zi) ν β
  let l₂ := blockLabel (phaseOld (fun b : ParityWindow a ε => F b.val.val) K)
    (Sum.elim (label ∘ gi) (label ∘ zi))
  let keep (i : G) := @decide (Sum.inr (.inl i) ∈ keptOccurrences M l₂ t₂) (Classical.propDecidable _)
  let r := chenRealizedRole (a := a) (ε := ε) gi zi ν keep
  have hc := chenRealizedRole_classes (a := a) (ε := ε) gi zi ν keep hmov
  let J := chenRoleGenerators r
  let V := recordSixRoleAssignmentClass r 5
  have hcert : Nonempty (ChenRoleStreamWitness M F K label (Subtype.val : J → Fin U.card)
      (Subtype.val : V → Fin U.card) test (Subtype.val : {i // test i} → Fin U.card) r R) := by
    apply chen_realized_role_certificate M F K label gi zi hmov test Subtype.val R ν hν hgap' β
      hfirst (fun i hi => hactivation i (by dsimp [ν] at hi; omega)) hkeepZ
      (p₁ ∘ ix) (p₂ ∘ ix)
    · intro i
      simpa only [hix, Function.comp_apply] using hp₁ (ix i)
    · intro i
      simpa only [hix, Function.comp_apply] using hp₂ (ix i)
    · intro i
      have hm := hmarks (ix i)
      rw [hZcomp] at hm
      have hh := (hR (ix i)).trans hm
      simpa only [heix, Function.comp_apply] using hh
    · exact fun i hi => (htest i).mpr (hRY i hi).1
  have hgc : J.card = Fintype.card G := by
    let f : G → J := fun i => ⟨gi i, (hc _).1.mpr (mem_range_self _)⟩
    rw [← Fintype.card_coe J]
    symm
    apply Fintype.card_of_bijective (f := f)
    refine ⟨fun i j he => Sum.inl.inj (hmov (congrArg Subtype.val he)), ?_⟩
    intro i
    obtain ⟨j, hj⟩ := (hc _).1.mp i.property
    exact ⟨j, Subtype.ext hj⟩
  have hzc : V.card = Z.card := by
    rw [← Fintype.card_coe V, ← Fintype.card_coe Z]
    let f : Z → V := fun j => ⟨zi j, (hc _).2.mpr (mem_range_self _)⟩
    symm
    apply Fintype.card_of_bijective (f := f)
    refine ⟨fun i j he => Sum.inr.inj (hmov (congrArg Subtype.val he)), ?_⟩
    intro i
    obtain ⟨j, hj⟩ := (hc _).2.mp i.property
    exact ⟨j, Subtype.ext hj⟩
  have hJD (i : Fin U.card) (hi : i ∈ J) : label i ∈ D h := by
    obtain ⟨j, rfl⟩ := (hc _).1.mp hi
    rw [hgi]
    exact hG (mem_range_self _)
  have hVY (i : Fin U.card) (hi : i ∈ V) : label i ∈ Y ∧ label i ∉ O := by
    obtain ⟨j, rfl⟩ := (hc _).2.mp hi
    rw [hzi]
    exact ⟨hZY j.property, fun hn => Set.disjoint_left.mp hZO j.property hn⟩
  have hgiinj : Function.Injective gi := fun i j he => Sum.inl.inj (hmov (show
    Sum.elim gi zi (.inl i) = Sum.elim gi zi (.inl j) from he))
  let A₀ : Finset G := Finset.univ.filter (fun i => τ i = 0)
  have hrole₁ (i : G) : r (gi i) = 1 ↔ τ i = 0 := by
    rw [show r (gi i) = _ from chenRealizedRole_gen gi zi ν keep hmov i]
    have hb : ν i = a ↔ τ i = 0 := by dsimp [ν]; omega
    by_cases hτ : τ i = 0
    · simp [hb, hτ]
    · by_cases hk : keep i = true <;> by_cases hp : ν i % 2 = (ε.val : ℤ) <;>
        simp [hb, hτ, hk, hp]
  have hA₀ : recordSixRoleAssignmentClass r 1 = A₀.map ⟨gi, hgiinj⟩ := by
    ext i
    simp only [recordSixRoleAssignmentClass, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Function.Embedding.coeFn_mk, A₀]
    constructor
    · intro hi
      obtain ⟨j, rfl⟩ := (hc i).1.mp ((mem_chenRoleGenerators r i).mpr (Or.inl hi))
      exact ⟨j, (hrole₁ j).mp hi, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact (hrole₁ j).mpr hj
  have hAset : ((A₀.map ⟨g, hg⟩ : Finset (Fin n)) : Set (Fin n)) = g '' {i | τ i = 0} := by
    ext e
    simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk, A₀,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_image, mem_setOf_eq]
  have hact : (recordSixRoleAssignmentClass r 1).card = natRank M (X a) := by
    have hF : F a = M.closure ∅ := guardedPath_early M hE κ D C h (by dsimp [a, activation]; omega)
    have hτ : {i | ν i ≤ a} = {i | τ i = 0} := by ext i; simp only [mem_setOf_eq]; dsimp [ν]; omega
    change (recordSixRoleAssignmentClass r 1).card = natRank M (nominalPath M hE κ D C h a)
    rw [hX, generatedPath]
    change _ = natRank M (M.closure (F a ∪ g '' {i | ν i ≤ a}))
    rw [hF, hτ, M.closure_union_closure_left_eq, empty_union, natRank_closure]
    rw [natRank, hA.eRk_eq_encard]
    change _ = (g '' {i | τ i = 0}).ncard
    rw [← hAset, Set.ncard_coe_finset, hA₀, Finset.card_map, Finset.card_map]
  have hdis : Disjoint (recordSixRoleAssignmentClass r 1 ∪ recordSixRoleAssignmentClass r 3 ∪ V) R := by
    apply Finset.disjoint_left.mpr
    intro i hi hRi
    rcases Finset.mem_union.mp hi with h13 | h5
    · have hJi : i ∈ J := by
        have h13' : r i = 1 ∨ r i = 3 := by
          simpa only [Finset.mem_union, recordSixRoleAssignmentClass, Finset.mem_filter,
            Finset.mem_univ, true_and] using h13
        rcases h13' with h1 | h3
        · exact (mem_chenRoleGenerators r i).mpr (Or.inl h1)
        · exact (mem_chenRoleGenerators r i).mpr (Or.inr (Or.inr (Or.inl h3)))
      obtain ⟨j, rfl⟩ := (hc _).1.mp hJi
      have h13' : r (gi j) = 1 ∨ r (gi j) = 3 := by
        simpa only [Finset.mem_union, recordSixRoleAssignmentClass, Finset.mem_filter,
          Finset.mem_univ, true_and] using h13
      have hnot : ¬ (τ j ≠ 0 ∧ ν j % 2 = (ε.val : ℤ)) := by
        intro ⟨ht, hp⟩
        have ha : ν j ≠ a := by dsimp [ν]; omega
        rw [show r (gi j) = _ from chenRealizedRole_gen gi zi ν keep hmov j] at h13'
        by_cases hk : keep j = true <;> simp [ha, hp, hk] at h13'
      let ii : {i // test i} := ⟨gi j, (htest _).mpr (hRY _ hRi).1⟩
      have hm := hmarks (ix ii)
      rw [hZcomp] at hm
      have hb : ei (ix ii) ∈ R := by rw [heix ii]; exact hRi
      have hg' : Function.Injective (label ∘ gi) := by rwa [hGcomp]
      have hpp := hp₁ (ix ii)
      rw [hix] at hpp
      change IsPivot M _ _ ((label ∘ gi) j) _ at hpp
      exact hnot ((chen_first_generator_pivot_mark M hE F ε (label ∘ gi) hg'
        τ hν j (hgap j) (p₁ (ix ii)) (hfirst j) hpp).mp (hm.mp ((hR _).mp hb)).1)
    · exact (hVY i h5).2 (hRY i hRi).2
  have himg : (label '' ↑(chenRoleGenerators r) : Set (Fin n)) = Set.range (label ∘ gi) := by
    have hJset : ((chenRoleGenerators r : Finset (Fin U.card)) : Set (Fin U.card)) =
        Set.range gi := by
      ext e
      simp only [Finset.mem_coe, Set.mem_range]
      exact (hc e).1
    rw [hJset]
    ext x
    constructor
    · rintro ⟨-, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨gi i, ⟨i, rfl⟩, rfl⟩

  refine ⟨r, R, (mem_chenFixedRoleFamily M F K label Yloc r R).mpr
    ⟨hdis, fun i hi => (htest i).mpr (hRY i hi).1,
      fun i hi => (htest i).mpr (hVY i hi).1, hcert⟩,
    hJD, hVY, hRY, hdis, ?_, hact, hzc.trans hZcard, ?_, himg⟩
  · change κ * J.card ≤ (D h).ncard
    rwa [hgc]
  · change safeLayerStatistic M hE κ D C T h (Y : Set (Fin n)) I ε + credit.card ≤ κ * V.card + R.card
    rw [hzc, hRc]
    exact hsafe

end TightCorner


