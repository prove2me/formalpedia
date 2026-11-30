-- Prove2me | solution 1 for TreeEquivalenceHORS.Equivalence.binary_encoding_reflects_tree_equality
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-21T18:22:27.074513+00:00
-- url     : https://prove2.me/submissions/4be30982-d9ed-45d4-99c7-e2022ad74bea

import Definitions.hex_8f.hex_ea.Def_TreeEquivalenceHORS_Equivalence_Encoding
import Theorems.hex_e1.hex_c0.Thm_TreeEquivalenceHORS_Equivalence_productive_tree_eq_iff_observations

namespace TreeEquivalenceHORS.Equivalence

private theorem ofArgs_args (τ : Ty) : Ty.ofArgs τ.args = τ := by
  induction τ with
  | o => rfl
  | arr σ τ _ ih => simp [Ty.args, Ty.ofArgs, ih]

private theorem args_ofArgs (l : List Ty) : (Ty.ofArgs l).args = l := by
  induction l <;> simp [Ty.ofArgs, Ty.args, *]

private theorem app_typed_inv {G : HORS} {ctx : List Ty} {t u : Tm} {τ : Ty}
    (h : G.typeOf ctx (t.app u) = some τ) :
    ∃ σ, G.typeOf ctx t = some (.arr σ τ) ∧ G.typeOf ctx u = some σ := by
  unfold HORS.typeOf at h
  split at h <;> simp_all

private theorem spine_typed {G : HORS} {ctx : List Ty} (t : Tm) {τ : Ty}
    (h : G.typeOf ctx t = some τ) :
    ∃ tys, G.typeOf ctx t.spine.1 = some (Ty.ofArgs (tys ++ τ.args)) ∧
      t.spine.2.map (G.typeOf ctx) = tys.map some := by
  induction t generalizing τ with
  | var i | nt i | tm i => exact ⟨[], by simpa [ofArgs_args, Tm.spine] using h, rfl⟩
  | app t u ih _ =>
    obtain ⟨σ, ht, hu⟩ := app_typed_inv h
    obtain ⟨tys, hhead, hargs⟩ := ih ht
    exact ⟨tys ++ [σ], by simpa [Tm.spine, Ty.args] using hhead,
      by simp [Tm.spine, hargs, hu]⟩

private theorem subst_typed {G : HORS} {ctx : List Ty} {args : List Tm}
    (htys : args.map (G.typeOf []) = ctx.map some) (t : Tm) {τ : Ty}
    (h : G.typeOf ctx t = some τ) : G.typeOf [] (t.subst args) = some τ := by
  induction t generalizing τ with
  | var i =>
    have hh := congrArg (fun l : List (Option Ty) => l[i]?) htys
    change ctx[i]? = some τ at h
    simp only [List.getElem?_map, h, Option.map_some] at hh
    cases ha : args[i]? with
    | none => simp [ha] at hh
    | some u => simpa [Tm.subst, List.getD_eq_getElem?_getD, ha] using Option.some.inj (by simpa [ha] using hh : some (G.typeOf [] u) = some (some τ))
  | nt i | tm i => exact h
  | app t u ih₁ ih₂ =>
    obtain ⟨σ, ht, hu⟩ := app_typed_inv h
    simp [Tm.subst, HORS.typeOf, ih₁ ht, ih₂ hu]

theorem step_typed {G : HORS} (hG : G.Valid) {t u : Tm}
    (ht : G.typeOf [] t = some .o) (hs : G.HeadStep t u) : G.typeOf [] u = some .o := by
  obtain ⟨tys, hhead, hargs⟩ := spine_typed t ht
  unfold HORS.HeadStep HORS.headStep at hs
  split at hs <;> try contradiction
  rename_i F args sp
  simp only [sp, HORS.typeOf, Ty.args, List.append_nil] at hhead
  simp only [sp] at hargs
  rw [hhead] at hs
  cases hr : G.rules[F]? with
  | none => simp [hr] at hs
  | some body =>
    simp only [hr, args_ofArgs] at hs
    split at hs <;> try contradiction
    obtain rfl := Option.some.inj hs
    apply subst_typed hargs
    have hi : F < G.nts.length := by simpa using (Option.isSome_iff_exists.mpr ⟨_, hhead⟩)
    simp only [HORS.Valid, HORS.valid, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hG
    simpa [HORS.ruleOK, hhead, hr, args_ofArgs] using hG.2 F hi

theorem headConv_typed {G : HORS} (hG : G.Valid) {t : Tm} (ht : G.typeOf [] t = some .o)
    {c : ℕ} {us : List Tm} (hc : G.HeadConv t c us) :
    G.alphabet[c]? = some us.length ∧ ∀ u ∈ us, G.typeOf [] u = some .o := by
  obtain ⟨v, hv, hsp⟩ := hc
  have htv : G.typeOf [] v = some .o := by
    clear hsp
    induction hv with
    | refl => exact ht
    | tail _ hs ih => exact step_typed hG ih hs
  obtain ⟨tys, hh, hu⟩ := spine_typed v htv
  simp only [hsp, HORS.typeOf, Ty.args, List.append_nil] at hh
  simp only [hsp] at hu
  cases he : G.alphabet[c]? with
  | none => simp [he] at hh
  | some r =>
    simp only [he, Option.map_some, Option.some.injEq] at hh
    have ha := congrArg Ty.args hh
    simp only [termTy, args_ofArgs] at ha
    subst tys
    have len := congrArg List.length hu
    simp only [List.length_map, List.length_replicate] at len
    refine ⟨by rw [len], fun u hm => ?_⟩
    have mem : G.typeOf [] u ∈ us.map (G.typeOf []) := List.mem_map_of_mem hm
    rw [hu] at mem
    simpa using (List.eq_of_mem_replicate (by simpa only [List.map_replicate] using mem))

theorem terminal_conv {G : HORS} {t : Tm} {c : ℕ} {args : List Tm}
    (head : t.spine = (.tm c, args)) (a : ℕ) (us : List Tm) :
    G.HeadConv t a us ↔ c = a ∧ args = us := by
  constructor
  · rintro ⟨t', hs, h⟩
    rcases hs.cases_head with rfl | ⟨v, step, _⟩
    · simpa [head] using h
    · simp [HORS.HeadStep, HORS.headStep, head] at step
  · rintro ⟨rfl, rfl⟩
    exact ⟨t, .refl, head⟩


theorem exposed_eq {t : Tm} {c : ℕ} {us : List Tm} :
    exposed t = some (c, us) ↔ t.spine = (.tm c, us) := by
  unfold exposed
  rcases t.spine with ⟨h, args⟩
  cases h <;> simp

theorem run_reaches (G : HORS) (t : Tm) (n : ℕ) :
    Relation.ReflTransGen G.HeadStep t (G.run n t) := by
  induction n generalizing t with
  | zero => exact .refl
  | succ n ih =>
    cases hs : G.headStep t with
    | none => simpa [HORS.run, hs] using (Relation.ReflTransGen.refl (r := G.HeadStep) (a := t))
    | some u => simpa [HORS.run, hs] using (ih u).head (show G.HeadStep t u from hs)

private theorem budget_of_steps {G : HORS} {t u : Tm} (h : Relation.ReflTransGen G.HeadStep t u) :
    ∃ n, G.run n t = u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, by simp only [HORS.run, show G.headStep _ = some _ from hs, hn]⟩

theorem headConv_unique {G : HORS} {t : Tm} {c a : ℕ} {us vs : List Tm}
    (hc : G.HeadConv t c us) (ha : G.HeadConv t a vs) : (c, us) = (a, vs) := by
  obtain ⟨u, hu, sp⟩ := hc
  induction hu using Relation.ReflTransGen.head_induction_on with
  | refl => exact Prod.ext (terminal_conv sp a vs |>.mp ha).1 (terminal_conv sp a vs |>.mp ha).2
  | head hs _ ih =>
    apply ih
    obtain ⟨v, hv, sv⟩ := ha
    rcases hv.cases_head with rfl | ⟨w, hw, tail⟩
    · simp [HORS.HeadStep, HORS.headStep, sv] at hs
    · exact ⟨v, Option.some.inj (hs.symm.trans hw) ▸ tail, sv⟩

theorem head_eq_some_iff {G : HORS} {t : Tm} {c : ℕ} {us : List Tm} :
    G.head t = some (c, us) ↔ G.HeadConv t c us := by
  classical
  unfold HORS.head
  split
  next hex =>
    constructor
    · exact fun h => ⟨_, run_reaches G t _, exposed_eq.mp h⟩
    · intro h
      obtain ⟨⟨a, vs⟩, hv⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
      exact hv.trans (congrArg some (headConv_unique ⟨_, run_reaches G t _, exposed_eq.mp hv⟩ h))
  next hn =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨v, h, hv⟩
    obtain ⟨n, rfl⟩ := budget_of_steps h
    exact hn ⟨n, Option.isSome_iff_exists.mpr ⟨_, exposed_eq.mpr hv⟩⟩

theorem obs_iff_value {G : HORS} (t : Tm) (w : List ℕ) (c : ℕ) :
    G.Obs t w c ↔ G.BTat t w = .term c := by
  induction w generalizing t with
  | nil =>
    simp only [HORS.Obs, ← head_eq_some_iff, HORS.BTat]
    cases G.head t with
    | none => simp
    | some p => rcases p with ⟨_, _⟩; simp
  | cons i w ih =>
    simp only [HORS.Obs, ← head_eq_some_iff, HORS.BTat]
    cases G.head t with
    | none => simp
    | some p =>
      rcases p with ⟨a, us⟩
      by_cases h : i < us.length <;> simp [h, ih]

private theorem sameRoot {T U : List ℕ → Lab} {a b : ℕ} (ha : T [] = .term a) (hb : U [] = .term b)
    (a₀ : a < 3) (b₀ : b < 3) (eq : encAt T = encAt U) : a = b := by
  have e := congrFun eq []
  have d := congrFun eq [0]
  rw [encAt.eq_def T, encAt.eq_def U] at e d
  interval_cases a <;> interval_cases b <;> simp_all

private def route (a i : ℕ) : List ℕ :=
  if a = 1 then [1] else if i = 0 then [1, 0] else if i = 1 then [1, 1, 0] else [1, 1, 1]

private theorem project_child (T : List ℕ → Lab) (a i : ℕ) (ha : T [] = .term a)
    (a₀ : a < 3) (hi : i < sigma0.getD a 0) (w : List ℕ) :
    encAt T (route a i ++ w) = encAt (fun v => T (i :: v)) w := by
  interval_cases a <;> simp [sigma0, List.getD_eq_getElem?_getD] at hi
  · subst i
    simp [route]
    rw [encAt.eq_def T]
    simp [ha]
  · interval_cases i <;> simp [route] <;> rw [encAt.eq_def T] <;> simp [ha]

private theorem encoded_obs_agree {G H : HORS} (vg : G.Valid) (vh : H.Valid)
    (ag : G.alphabet = sigma0) (ah : H.alphabet = sigma0) (w : List ℕ) (t u : Tm)
    (ht : G.typeOf [] t = some .o) (hu : H.typeOf [] u = some .o)
    (eq : encAt (G.BTat t) = encAt (H.BTat u)) (a b : ℕ)
    (og : G.Obs t w a) (oh : H.Obs u w b) : a = b := by
  have root_agree {t u : Tm} (ht : G.typeOf [] t = some .o) (hu : H.typeOf [] u = some .o)
      {a b : ℕ} {xs ys : List Tm} (hg : G.HeadConv t a xs) (hh : H.HeadConv u b ys)
      (eq : encAt (G.BTat t) = encAt (H.BTat u)) : a = b := by
    obtain ⟨rg, _⟩ := headConv_typed vg ht hg
    obtain ⟨rh, _⟩ := headConv_typed vh hu hh
    rw [ag] at rg
    rw [ah] at rh
    apply sameRoot ((obs_iff_value t [] a).mp ⟨_, hg⟩) ((obs_iff_value u [] b).mp ⟨_, hh⟩) _ _ eq
    · simpa [sigma0] using Option.isSome_iff_exists.mpr ⟨_, rg⟩
    · simpa [sigma0] using Option.isSome_iff_exists.mpr ⟨_, rh⟩
  induction w generalizing t u with
  | nil => obtain ⟨xs, hg⟩ := og; obtain ⟨ys, hh⟩ := oh; exact root_agree ht hu hg hh eq
  | cons i w ih =>
    obtain ⟨c, xs, hg, hi, hgo⟩ := og
    obtain ⟨k, ys, hh, hj, hho⟩ := oh
    obtain rfl := root_agree ht hu hg hh eq
    obtain ⟨rg, tg⟩ := headConv_typed vg ht hg
    obtain ⟨rh, th⟩ := headConv_typed vh hu hh
    rw [ag] at rg
    have ac : c < 3 := by simpa [sigma0] using Option.isSome_iff_exists.mpr ⟨_, rg⟩
    have ic : i < sigma0.getD c 0 := by simpa [List.getD_eq_getElem?_getD, rg] using hi
    apply ih _ _ (tg _ (List.getElem_mem _)) (th _ (List.getElem_mem _)) _ hgo hho
    funext v
    have h := congrFun eq (route c i ++ v)
    rw [project_child _ _ _ ((obs_iff_value t [] c).mp ⟨_, hg⟩) ac ic,
        project_child _ _ _ ((obs_iff_value u [] c).mp ⟨_, hh⟩) ac ic] at h
    simpa [HORS.BTat, head_eq_some_iff.mpr hg, head_eq_some_iff.mpr hh, hi, hj] using h


private theorem proved_here (G H : HORS) (vg : G.Valid) (vh : H.Valid)
    (ag : G.alphabet = sigma0) (ah : H.alphabet = sigma0) (pg : G.Prod) (ph : H.Prod) :
    encAt G.BT = encAt H.BT ↔ G.BT = H.BT := by
  refine ⟨fun eq => (productive_tree_eq_iff_observations vg vh (ag.trans ah.symm) pg ph).mpr ?_,
    congrArg encAt⟩
  have start_ty (K : HORS) (v : K.Valid) : K.typeOf [] (.nt K.start) = some .o := by
    simp only [HORS.Valid, HORS.valid, Bool.and_eq_true, beq_iff_eq] at v
    exact v.1.2
  intro w a b _ _ hg hh
  exact encoded_obs_agree vg vh ag ah w _ _ (start_ty _ vg) (start_ty _ vh) eq a b hg hh

end TreeEquivalenceHORS.Equivalence

open TreeEquivalenceHORS.Equivalence

theorem solution (G H : HORS) (vg : G.Valid) (vh : H.Valid)
    (ag : G.alphabet = sigma0) (ah : H.alphabet = sigma0) (pg : G.Prod) (ph : H.Prod) :
    encAt G.BT = encAt H.BT ↔ G.BT = H.BT := proved_here G H vg vh ag ah pg ph
