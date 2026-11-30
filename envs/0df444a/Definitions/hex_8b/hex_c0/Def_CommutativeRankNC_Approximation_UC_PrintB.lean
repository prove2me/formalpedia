-- Prove2me | Definitions.hex_8b.hex_c0.Def_CommutativeRankNC_Approximation_UC_PrintB
-- name    : CommutativeRankNC_Approximation_UC_PrintB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:30:47.104852+00:00
-- url     : https://prove2.me/theorems/8bc057eb-2389-59e2-8686-9c86398d2875
-- title:
--   Array programs with polynomial bounds give uniform Boolean NC families
-- statement:
--   If an array program $P$ satisfies $\mathrm{BoundedBy}(P,N,(N+2)^c)$ for all $N$ and its circuits have depth at most $C\,(\lfloor\log_2(N+2)\rfloor+1)^e$, then the family $N\mapsto$ `circuitOf P N` is logspace uniform of polynomial size and depth $O(\log^e N)$, i.e. it satisfies `BooleanNC e`.
--
--   The proof writes a counter-machine printer for the circuit encoding (all index arithmetic stays below $(N+2)^{O(c)}$, so registers need $O(\log N)$ bits) and applies the counter-machine-to-logspace simulation.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_5a.hex_00.Def_CommutativeRankNC_Approximation_UC_PrintA
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace CommutativeRankNC.Approximation.UC.PR
open CommutativeRankNC.Approximation UC KarpLiptonOM QAlgorithms.LocalHamiltonian
def cl (r : ℕ) : E → E
  | .N => .N
  | .v i => if i < r then .v i else .c 0
  | .c k => .c k
  | .add a b => .add (cl r a) (cl r b)
  | .sub a b => .sub (cl r a) (cl r b)
  | .mul a b => .mul (cl r a) (cl r b)
  | .div a b => .div (cl r a) (cl r b)
  | .mod a b => .mod (cl r a) (cl r b)
  | .pow2 a => .pow2 (cl r a)
  | .lt a b x y => .lt (cl r a) (cl r b) (cl r x) (cl r y)
  | .iter n f x => .iter (cl r n) (cl (r + 2) f) (cl r x)
theorem cl_spec (N : ℕ) : ∀ (e : E) (r : ℕ) (τ σ : List ℕ), τ.length = r →
    (cl r e).eval N (τ ++ σ) = e.eval N τ ∧ lm N (τ ++ σ) (cl r e) = lm N τ e
  | .N, r, τ, σ, h => ⟨rfl, rfl⟩
  | .v i, r, τ, σ, h => by
    have : (if i < r then E.v i else E.c 0).eval N (τ ++ σ) = (E.v i).eval N τ := by
      split_ifs with hi
      · simp only [E.eval]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      · simp only [E.eval]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    refine ⟨this, ?_⟩
    simp only [cl]
    split_ifs with hi
    · simp only [lm]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    · simp only [lm]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  | .c k, r, τ, σ, h => ⟨rfl, rfl⟩
  | .add a b, r, τ, σ, h => by
    obtain ⟨a1, a2⟩ := cl_spec N a r τ σ h
    obtain ⟨b1, b2⟩ := cl_spec N b r τ σ h
    refine ⟨?_, ?_⟩ <;> simp only [cl, E.eval, lm, a1, a2, b1, b2]
  | .sub a b, r, τ, σ, h => by
    obtain ⟨a1, a2⟩ := cl_spec N a r τ σ h
    obtain ⟨b1, b2⟩ := cl_spec N b r τ σ h
    refine ⟨?_, ?_⟩ <;> simp only [cl, E.eval, lm, a1, a2, b1, b2]
  | .mul a b, r, τ, σ, h => by
    obtain ⟨a1, a2⟩ := cl_spec N a r τ σ h
    obtain ⟨b1, b2⟩ := cl_spec N b r τ σ h
    refine ⟨?_, ?_⟩ <;> simp only [cl, E.eval, lm, a1, a2, b1, b2]
  | .div a b, r, τ, σ, h => by
    obtain ⟨a1, a2⟩ := cl_spec N a r τ σ h
    obtain ⟨b1, b2⟩ := cl_spec N b r τ σ h
    refine ⟨?_, ?_⟩ <;> simp only [cl, E.eval, lm, a1, a2, b1, b2]
  | .mod a b, r, τ, σ, h => by
    obtain ⟨a1, a2⟩ := cl_spec N a r τ σ h
    obtain ⟨b1, b2⟩ := cl_spec N b r τ σ h
    refine ⟨?_, ?_⟩ <;> simp only [cl, E.eval, lm, a1, a2, b1, b2]
  | .pow2 a, r, τ, σ, h => by
    obtain ⟨a1, a2⟩ := cl_spec N a r τ σ h
    refine ⟨?_, ?_⟩ <;> simp only [cl, E.eval, lm, a1, a2]
  | .lt a b x y, r, τ, σ, h => by
    obtain ⟨a1, a2⟩ := cl_spec N a r τ σ h
    obtain ⟨b1, b2⟩ := cl_spec N b r τ σ h
    obtain ⟨x1, x2⟩ := cl_spec N x r τ σ h
    obtain ⟨y1, y2⟩ := cl_spec N y r τ σ h
    refine ⟨?_, ?_⟩ <;> simp only [cl, E.eval, lm, a1, a2, b1, b2, x1, x2, y1, y2]
  | .iter n f x, r, τ, σ, h => by
    obtain ⟨n1, n2⟩ := cl_spec N n r τ σ h
    obtain ⟨x1, x2⟩ := cl_spec N x r τ σ h
    have hf : ∀ p q : ℕ, (cl (r + 2) f).eval N (p :: q :: (τ ++ σ)) = f.eval N (p :: q :: τ) ∧
        lm N (p :: q :: (τ ++ σ)) (cl (r + 2) f) = lm N (p :: q :: τ) f := fun p q =>
      cl_spec N f (r + 2) (p :: q :: τ) σ (by simp [h])
    have hstep : istep (cl (r + 2) f) N (τ ++ σ) = istep f N τ := by
      funext p; simp only [istep, (hf p.1 p.2).1]
    refine ⟨?_, ?_⟩
    · show ((istep (cl (r + 2) f) N (τ ++ σ))^[(cl r n).eval N (τ ++ σ)] ((cl r x).eval N (τ ++ σ), 0)).1 = _
      rw [hstep, n1, x1]; rfl
    · simp only [cl, lm, n1, n2, x1, x2, hstep]
      congr 1
      apply List.foldl_ext
      intro mx j _
      rw [(hf _ _).2]
theorem cl0_eval (N : ℕ) (e : E) (σ : List ℕ) : (cl 0 e).eval N σ = e.eval N [] :=
  (cl_spec N e 0 [] σ rfl).1
theorem cl0_lm (N : ℕ) (e : E) (σ : List ℕ) : lm N σ (cl 0 e) = lm N [] e :=
  (cl_spec N e 0 [] σ rfl).2
def prodE : List E → E
  | [] => .c 1
  | d :: ds => .mul d (prodE ds)
def sumE : List E → E
  | [] => .c 0
  | x :: xs => .add x (sumE xs)
def linE : List E → List E → E
  | [], _ => .c 0
  | d :: ds, es => .add (.mul (es.headD (.c 0)) (prodE ds)) (linE ds es.tail)
def rangeChk : List E → List E → E → E
  | [], [], t => t
  | e :: es, d :: ds, t => .lt e d (rangeChk es ds t) (.c 0)
  | _, _, _ => .c 0
def cdims (d : Decl) : List E := d.dims.map (cl 0)
def sizeE (d : Decl) : E := prodE (cdims d)
def offE (P : Prog) (b : ℕ) : E := .add .N (sumE ((P.decls.take b).map sizeE))
def varsE (k : ℕ) : List E := (List.range k).map E.v
def flagE (P : Prog) (a k : ℕ) : Ref → E
  | .inp e => .lt e .N (.c 1) (.c 0)
  | .arr b es =>
    match P.decls[b]? with
    | none => .c 0
    | some d => rangeChk es (cdims d)
        (if b < a then .c 1 else if b = a then .lt (linE (cdims d) es) (linE (cdims d) (varsE k)) (.c 1) (.c 0)
          else .c 0)
def valE (P : Prog) : Ref → E
  | .inp e => e
  | .arr b es =>
    match P.decls[b]? with
    | none => .c 0
    | some d => .add (offE P b) (linE (cdims d) es)
theorem prodE_eval (N : ℕ) (σ : List ℕ) : ∀ ds : List E,
    (prodE ds).eval N σ = (ds.map (E.eval N σ)).prod
  | [] => rfl
  | d :: ds => by simp [prodE, E.eval, prodE_eval N σ ds]
theorem sumE_eval (N : ℕ) (σ : List ℕ) : ∀ xs : List E,
    (sumE xs).eval N σ = (xs.map (E.eval N σ)).sum
  | [] => rfl
  | x :: xs => by simp [sumE, E.eval, sumE_eval N σ xs]
theorem cdims_eval (N : ℕ) (σ : List ℕ) (d : Decl) : (cdims d).map (E.eval N σ) = d.dimsN N := by
  simp [cdims, Decl.dimsN, cl0_eval]
theorem sizeE_eval (N : ℕ) (σ : List ℕ) (d : Decl) : (sizeE d).eval N σ = d.sizeN N := by
  rw [sizeE, prodE_eval, cdims_eval]; rfl
theorem offE_eval (P : Prog) (N b : ℕ) (σ : List ℕ) : (offE P b).eval N σ = offN P N b := by
  simp only [offE, E.eval, sumE_eval, List.map_map, offN]
  congr 2
  apply List.map_congr_left
  intro d _; exact sizeE_eval N σ d
theorem linE_eval (N : ℕ) (σ : List ℕ) : ∀ (ds es : List E),
    (linE ds es).eval N σ = lin (ds.map (E.eval N σ)) (es.map (E.eval N σ))
  | [], es => rfl
  | d :: ds, es => by
    simp only [linE, E.eval, List.map_cons, lin, prodE_eval, linE_eval N σ ds es.tail, List.map_tail]
    cases es <;> rfl
theorem varsE_eval (N : ℕ) (σ : List ℕ) : (varsE σ.length).map (E.eval N σ) = σ := by
  apply List.ext_getElem (by simp [varsE])
  intro i h1 h2
  simp [varsE, E.eval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
theorem rangeChk_eval (N : ℕ) (σ : List ℕ) (t : E) : ∀ (es ds : List E),
    (rangeChk es ds t).eval N σ =
      if List.Forall₂ (· < ·) (es.map (E.eval N σ)) (ds.map (E.eval N σ)) then t.eval N σ else 0
  | [], [] => by simp [rangeChk]
  | [], d :: ds => by simp [rangeChk, E.eval]
  | e :: es, [] => by simp [rangeChk, E.eval]
  | e :: es, d :: ds => by
    simp only [rangeChk, E.eval, rangeChk_eval N σ t es ds, List.map_cons, List.forall₂_cons]
    by_cases h : e.eval N σ < d.eval N σ
    · simp [h]
    · simp [h]
theorem declAt_eq (P : Prog) (b : ℕ) (d : Decl) (h : P.decls[b]? = some d) : declAt P b = d := by
  simp [declAt, List.getD_eq_getElem?_getD, h]
theorem flagE_eval (P : Prog) (N a : ℕ) (σ : List ℕ) (r : Ref) :
    (flagE P a σ.length r).eval N σ =
      if (r.resolve P N a (lin ((declAt P a).dimsN N) σ) σ).isSome then 1 else 0 := by
  cases r with
  | inp e =>
    simp only [flagE, E.eval, Ref.resolve]
    by_cases h : e.eval N σ < N <;> simp [h]
  | arr b es =>
    simp only [flagE, Ref.resolve]
    split
    next hd => simp [hd, E.eval]
    next d hd =>
      simp only [hd]
      rw [rangeChk_eval, cdims_eval]
      by_cases hf : List.Forall₂ (· < ·) (es.map (E.eval N σ)) (d.dimsN N)
      · rw [if_pos hf]
        by_cases hba : b < a
        · simp [hba, hf, E.eval]
        · by_cases hba' : b = a
          · subst hba'
            rw [declAt_eq P b d hd]
            simp only [lt_irrefl, if_false, if_true, E.eval, linE_eval, cdims_eval, varsE_eval]
            by_cases hl : lin (d.dimsN N) (es.map (E.eval N σ)) < lin (d.dimsN N) σ
            · simp [hl, hf]
            · simp [hl, hf]
          · simp [hba, hba', E.eval]
      · rw [if_neg hf]; simp [hf]
theorem valE_eval (P : Prog) (N a cur : ℕ) (σ : List ℕ) (r : Ref) (w : ℕ)
    (h : r.resolve P N a cur σ = some w) : (valE P r).eval N σ = w := by
  cases r with
  | inp e =>
    simp only [Ref.resolve] at h
    split_ifs at h; cases h; rfl
  | arr b es =>
    simp only [Ref.resolve] at h
    rcases hd : P.decls[b]? with _ | d
    · rw [hd] at h; simp at h
    · rw [hd] at h; simp only at h
      split_ifs at h; cases h
      simp only [valE, hd, E.eval, offE_eval, linE_eval, cdims_eval]
theorem prodE_lm (N B : ℕ) (σ : List ℕ) (hB : 1 < B) : ∀ ds : List E,
    (∀ d ∈ ds, lm N σ d < B) → (∀ k, ((ds.map (E.eval N σ)).drop k).prod < B) →
    lm N σ (prodE ds) < B
  | [], _, _ => by simp [prodE, lm]; omega
  | d :: ds, h1, h2 => by
    simp only [prodE, lm, max_lt_iff, prodE_eval]
    refine ⟨?_, h1 d (by simp), prodE_lm N B σ hB ds (fun x hx => h1 x (by simp [hx]))
      (fun k => by have := h2 (k + 1); simpa using this)⟩
    have := h2 0; simpa using this
theorem sumE_lm (N B : ℕ) (σ : List ℕ) (hB : 0 < B) : ∀ xs : List E,
    (∀ x ∈ xs, lm N σ x < B) → (xs.map (E.eval N σ)).sum < B → lm N σ (sumE xs) < B
  | [], _, _ => by simp [sumE, lm]; omega
  | x :: xs, h1, h2 => by
    simp only [sumE, lm, max_lt_iff, sumE_eval]
    simp only [List.map_cons, List.sum_cons] at h2
    exact ⟨h2, h1 x (by simp), sumE_lm N B σ hB xs (fun y hy => h1 y (by simp [hy])) (by omega)⟩
theorem lin_cons_ge (i : ℕ) (ds idx : List ℕ) : i * ds.prod ≤ lin (0 :: ds) (i :: idx) ∧
    lin ds idx ≤ lin (0 :: ds) (i :: idx) := by
  simp only [lin, List.headD_cons, List.tail_cons]; omega
theorem linE_lm (N B : ℕ) (σ : List ℕ) (hB : 1 < B) : ∀ (ds es : List E),
    List.Forall₂ (· < ·) (es.map (E.eval N σ)) (ds.map (E.eval N σ)) →
    (∀ d ∈ ds, lm N σ d < B) → (∀ e ∈ es, lm N σ e < B) →
    (∀ k, ((ds.map (E.eval N σ)).drop k).prod < B) → lm N σ (linE ds es) < B
  | [], es, _, _, _, _ => by simp [linE, lm]; omega
  | d :: ds, [], hf, _, _, _ => by simp at hf
  | d :: ds, e :: es, hf, h1, h2, h3 => by
    simp only [List.map_cons, List.forall₂_cons] at hf
    have hl := lin_lt _ _ (List.Forall₂.cons hf.1 hf.2)
    have h30 := h3 0
    simp only [List.drop_zero, List.map_cons] at h30
    simp only [linE, lm, max_lt_iff, E.eval, List.headD_cons, List.tail_cons, prodE_eval, linE_eval]
    simp only [lin, List.headD_cons, List.tail_cons] at hl
    refine ⟨by omega, ⟨by omega, h2 e (by simp), prodE_lm N B σ hB ds (fun x hx => h1 x (by simp [hx]))
      (fun k => by have := h3 (k + 1); simpa using this)⟩,
      linE_lm N B σ hB ds es hf.2 (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx]))
        (fun k => by have := h3 (k + 1); simpa using this)⟩
theorem rangeChk_lm (N B : ℕ) (σ : List ℕ) (t : E) (hB : 0 < B) : ∀ (es ds : List E),
    (∀ d ∈ ds, lm N σ d < B) → (∀ e ∈ es, lm N σ e < B) →
    (List.Forall₂ (· < ·) (es.map (E.eval N σ)) (ds.map (E.eval N σ)) → lm N σ t < B) →
    lm N σ (rangeChk es ds t) < B
  | [], [], _, _, ht => ht List.Forall₂.nil
  | [], d :: ds, _, _, _ => by simp [rangeChk, lm]; omega
  | e :: es, [], _, _, _ => by simp [rangeChk, lm]; omega
  | e :: es, d :: ds, h1, h2, ht => by
    simp only [rangeChk, lm, max_lt_iff]
    refine ⟨⟨h2 e (by simp), h1 d (by simp)⟩, ?_⟩
    split_ifs with h
    · exact rangeChk_lm N B σ t hB es ds (fun x hx => h1 x (by simp [hx]))
        (fun x hx => h2 x (by simp [hx])) (fun hf => ht (by simp only [List.map_cons]; exact List.Forall₂.cons h hf))
    · omega
theorem offN_le_total (P : Prog) (N b : ℕ) : offN P N b ≤ N + (gatesN P N).length := by
  have h1 := gatesN_length P N
  have h2 := N_le_offN P N P.decls.length
  by_cases hb : b ≤ P.decls.length
  · have := offN_mono P N hb; omega
  · have : offN P N b = offN P N P.decls.length := by
      simp only [offN]; rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    omega
theorem getD_lt_of_forall₂ (B : ℕ) (σ ds : List ℕ) (h : List.Forall₂ (· < ·) σ ds) (hds : ∀ y ∈ ds, y < B)
    (hB0 : 0 < B) : ∀ i, σ.getD i 0 < B := by
  induction h with
  | nil => intro i; simpa using hB0
  | cons h1 h2 ih =>
    intro i
    cases i with
    | zero => simp only [List.getD_cons_zero]; exact lt_trans h1 (hds _ (by simp))
    | succ i => simp only [List.getD_cons_succ]; exact ih (fun y hy => hds y (by simp [hy])) i
section bounds
variable (P : Prog) (N B : ℕ) (hB : BoundedBy P N B)
include hB
theorem bB_one : 1 < B := by have := hB.1; omega
theorem bB_N : N < B := by have := hB.1; omega
theorem bB_dim (d : Decl) (hd : d ∈ P.decls) : ∀ y ∈ d.dimsN N, y < B := by
  intro y hy
  simp only [Decl.dimsN, List.mem_map] at hy
  obtain ⟨e, he, rfl⟩ := hy
  exact lt_of_le_of_lt (le_trans (eval_le_lm N e []) (lm_le_maxv N e [])) (hB.2.1 d hd e he)
theorem bB_cdims (d : Decl) (hd : d ∈ P.decls) (σ : List ℕ) : ∀ e ∈ cdims d, lm N σ e < B := by
  intro e he
  simp only [cdims, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  rw [cl0_lm]
  exact lt_of_le_of_lt (lm_le_maxv N e' []) (hB.2.1 d hd e' he')
theorem bB_suffix (d : Decl) (hd : d ∈ P.decls) (σ : List ℕ) :
    ∀ k, (((cdims d).map (E.eval N σ)).drop k).prod < B := by
  intro k; rw [cdims_eval]; exact hB.2.2.1 d hd k
theorem bB_sizeE (d : Decl) (hd : d ∈ P.decls) (σ : List ℕ) : lm N σ (sizeE d) < B :=
  prodE_lm N B σ (bB_one P N B hB) _ (bB_cdims P N B hB d hd σ) (bB_suffix P N B hB d hd σ)
theorem bB_offE (b : ℕ) (σ : List ℕ) : lm N σ (offE P b) < B := by
  have h1 := offN_le_total P N b
  have h2 := hB.1
  have hv : N + (sumE ((P.decls.take b).map sizeE)).eval N σ = offN P N b := offE_eval P N b σ
  have hN : E.eval N σ E.N = N := rfl
  simp only [offE, lm, max_lt_iff, hN]
  refine ⟨by omega, by omega, sumE_lm N B σ (by omega) _ ?_ (by rw [← sumE_eval]; omega)⟩
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  exact bB_sizeE P N B hB d (List.mem_of_mem_take hd) σ
theorem bB_flagE (a : ℕ) (σ : List ℕ) (hσ : σ ∈ indices ((declAt P a).dimsN N)) (r : Ref)
    (hr : ∀ e ∈ r.exprs, lm N σ e < B) : lm N σ (flagE P a σ.length r) < B := by
  have h1 := bB_one P N B hB
  cases r with
  | inp e =>
    simp only [flagE, lm, max_lt_iff]
    refine ⟨⟨hr e (by simp [Ref.exprs]), bB_N P N B hB⟩, ?_⟩
    split_ifs <;> omega
  | arr b es =>
    simp only [flagE]
    split
    next hd => simp [lm]; omega
    next d hd =>
      have hdm : d ∈ P.decls := List.mem_of_getElem? hd
      apply rangeChk_lm N B σ _ (by omega) es (cdims d) (bB_cdims P N B hB d hdm σ) hr
      intro hf
      split_ifs with hba hba'
      · simp [lm]; omega
      · subst hba'
        have hda := declAt_eq P b d hd
        rw [hda] at hσ
        have hσ2 := mem_indices _ _ hσ
        simp only [lm, max_lt_iff]
        refine ⟨⟨linE_lm N B σ h1 _ _ hf (bB_cdims P N B hB d hdm σ) hr (bB_suffix P N B hB d hdm σ),
          linE_lm N B σ h1 _ _ ?_ (bB_cdims P N B hB d hdm σ) ?_ (bB_suffix P N B hB d hdm σ)⟩, ?_⟩
        · rw [varsE_eval, cdims_eval]; exact hσ2
        · intro e he
          simp only [varsE, List.mem_map] at he
          obtain ⟨i, -, rfl⟩ := he
          simp only [lm]
          exact getD_lt_of_forall₂ B σ _ hσ2 (bB_dim P N B hB d hdm) (by omega) i
        · split_ifs <;> omega
      · simp [lm]; omega
theorem bB_valE (a cur : ℕ) (σ : List ℕ) (r : Ref) (w : ℕ) (hw : r.resolve P N a cur σ = some w)
    (hr : ∀ e ∈ r.exprs, lm N σ e < B) : lm N σ (valE P r) < B := by
  have h1 := bB_one P N B hB
  cases r with
  | inp e => exact hr e (by simp [Ref.exprs])
  | arr b es =>
    simp only [Ref.resolve] at hw
    rcases hd : P.decls[b]? with _ | d
    · rw [hd] at hw; simp at hw
    · rw [hd] at hw; simp only at hw
      split_ifs at hw with hc
      cases hw
      obtain ⟨hb, hd'⟩ := List.getElem?_eq_some_iff.1 hd
      have hdm : d ∈ P.decls := List.mem_of_getElem? hd
      have hl := lin_lt _ _ hc.1
      have hs := offN_size_le P N b hb
      rw [hd'] at hs
      simp only [Decl.sizeN] at hs
      have h2 := hB.1
      simp only [valE, hd, lm, max_lt_iff, offE_eval, linE_eval, cdims_eval]
      refine ⟨by omega, bB_offE P N B hB b σ, linE_lm N B σ h1 _ _ (by rw [cdims_eval]; exact hc.1)
        (bB_cdims P N B hB d hdm σ) hr (bB_suffix P N B hB d hdm σ)⟩
end bounds
end CommutativeRankNC.Approximation.UC.PR
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace CommutativeRankNC.Approximation.UC.PR
open CommutativeRankNC.Approximation UC KarpLiptonOM QAlgorithms.LocalHamiltonian
def InvB (N : ℕ) (σ : List ℕ) (s : CState) : Prop :=
  s.regs 0 = N ∧ s.regs 8 = 0 ∧ ∀ i < σ.length, s.regs (9 + 2 * i) = σ.getD i 0
theorem InvB_mono {N : ℕ} {σ : List ℕ} {s s' : CState} (h : InvB N σ s)
    (hf : ∀ r, (r = 0 ∨ r = 8 ∨ (9 ≤ r ∧ r < 9 + 2 * σ.length)) → s'.regs r = s.regs r) :
    InvB N σ s' :=
  ⟨by rw [hf 0 (by omega)]; exact h.1, by rw [hf 8 (by omega)]; exact h.2.1,
    fun i hi => by rw [hf _ (by omega)]; exact h.2.2 i hi⟩
def vrB (k : ℕ) (i : ℕ) : ℕ := if i < k then 9 + 2 * i else 8
theorem runE (W N sb dst : ℕ) (vr : ℕ → ℕ) (σ : List ℕ) (e : E) (s : CState) (hdst : dst < sb)
    (h0 : dst ≠ 0) (hvr : ∀ i, vr i < sb ∧ vr i ≠ dst) (hN : s.regs 0 = N)
    (hσ : ∀ i, s.regs (vr i) = σ.getD i 0) (hl : lm N σ e < 2 ^ W) :
    ∃ s', ExecB W (compE 0 vr e dst sb) s s' ∧ s'.out = s.out ∧ s'.regs dst = e.eval N σ ∧
      ∀ r < sb, r ≠ dst → s'.regs r = s.regs r :=
  compE_spec W 0 e vr N σ dst sb s hdst (by omega) (Ne.symm h0) (fun i _ => hvr i) hN
    (fun i _ => hσ i) hl
theorem runB (W N : ℕ) (σ : List ℕ) (sb dst : ℕ) (e : E) (s : CState) (hsb : 9 + 2 * σ.length ≤ sb)
    (hd1 : 3 ≤ dst) (hd2 : dst ≤ 7) (hI : InvB N σ s) (hl : lm N σ e < 2 ^ W) :
    ∃ s', ExecB W (compE 0 (vrB σ.length) e dst sb) s s' ∧ s'.out = s.out ∧
      s'.regs dst = e.eval N σ ∧ ∀ r < sb, r ≠ dst → s'.regs r = s.regs r := by
  apply runE W N sb dst _ σ e s (by omega) (by omega) _ hI.1 _ hl
  · intro i; unfold vrB; split_ifs <;> omega
  · intro i; unfold vrB; split_ifs with h
    · exact hI.2.2 i h
    · rw [hI.2.1, List.getD_eq_default _ _ (by omega)]
theorem emit3 (W : ℕ) (b1 b2 b3 : Bool) (s : CState) :
    ExecB W (.seq (.emit b1) (.seq (.emit b2) (.emit b3))) s ⟨s.regs, s.out ++ [b1, b2, b3]⟩ := by
  have h := ex_seq (ExecB.emit (W := W) b1 s) (ex_seq (ExecB.emit (W := W) b2 _)
    (ExecB.emit (W := W) b3 _))
  simpa using h
theorem emit2 (W : ℕ) (b1 b2 : Bool) (c : Cmd) (s s' : CState)
    (h : ExecB W c ⟨s.regs, s.out ++ [b1, b2]⟩ s') :
    ExecB W (.seq (.emit b1) (.seq (.emit b2) c)) s s' := by
  have h1 := ExecB.emit (W := W) b1 s
  have h2 := ExecB.emit (W := W) b2 ⟨s.regs, s.out ++ [b1]⟩
  simp only [List.append_assoc, List.singleton_append] at h2
  exact ex_seq h1 (ex_seq h2 h)
def emitF : Cmd := .seq (.emit false) (.seq (.emit false) (.emit false))
def bodyC (P : Prog) (a k sb : ℕ) : Body → Cmd
  | .const b => .seq (.emit false) (.seq (.emit false) (.emit b))
  | .not r => .seq (compE 0 (vrB k) (flagE P a k r) 4 sb)
      (.ifz 4 emitF (.seq (compE 0 (vrB k) (valE P r) 5 sb)
        (.seq (.emit false) (.seq (.emit true) (printBin 5 sb)))))
  | .and r q => .seq (compE 0 (vrB k) (.mul (flagE P a k r) (flagE P a k q)) 4 sb)
      (.ifz 4 emitF (.seq (compE 0 (vrB k) (valE P r) 5 sb) (.seq (compE 0 (vrB k) (valE P q) 6 sb)
        (.seq (.emit true) (.seq (.emit false) (.seq (printBin 5 sb) (printBin 6 sb)))))))
  | .or r q => .seq (compE 0 (vrB k) (.mul (flagE P a k r) (flagE P a k q)) 4 sb)
      (.ifz 4 emitF (.seq (compE 0 (vrB k) (valE P r) 5 sb) (.seq (compE 0 (vrB k) (valE P q) 6 sb)
        (.seq (.emit true) (.seq (.emit true) (.seq (printBin 5 sb) (printBin 6 sb)))))))
  | .ite e₁ e₂ t f => .seq (compE 0 (vrB k) (.lt e₁ e₂ (.c 1) (.c 0)) 4 sb)
      (.ifz 4 (bodyC P a k sb f) (bodyC P a k sb t))
section body
variable (W N B : ℕ) (P : Prog) (hB : BoundedBy P N B) (hBW : B ≤ 2 ^ W) (h4 : 4 ≤ 2 ^ W)
  (a : ℕ) (σ : List ℕ) (hσ : σ ∈ indices ((declAt P a).dimsN N)) (sb : ℕ)
  (hsb : 9 + 2 * σ.length ≤ sb)
include hB hBW h4 hσ hsb
theorem bin_spec (r q : Ref) (b2 : Bool)
    (hr : ∀ e ∈ r.exprs, lm N σ e < B) (hq : ∀ e ∈ q.exprs, lm N σ e < B)
    (s : CState) (hI : InvB N σ s) :
    ∃ s', ExecB W (.seq (compE 0 (vrB σ.length) (.mul (flagE P a σ.length r) (flagE P a σ.length q)) 4 sb)
      (.ifz 4 emitF (.seq (compE 0 (vrB σ.length) (valE P r) 5 sb) (.seq (compE 0 (vrB σ.length) (valE P q) 6 sb)
        (.seq (.emit true) (.seq (.emit b2) (.seq (printBin 5 sb) (printBin 6 sb)))))))) s s' ∧
      s'.out = s.out ++ (match r.resolve P N a (lin ((declAt P a).dimsN N) σ) σ,
          q.resolve P N a (lin ((declAt P a).dimsN N) σ) σ with
        | some i, some j => [true, b2] ++ encBin i ++ encBin j
        | _, _ => [false, false, false]) ∧
      ∀ r' < sb, r' ≠ 4 → r' ≠ 5 → r' ≠ 6 → s'.regs r' = s.regs r' := by
  have h1 := bB_one P N B hB
  have hfr := bB_flagE P N B hB a σ hσ r hr
  have hfq := bB_flagE P N B hB a σ hσ q hq
  have er := flagE_eval P N a σ r
  have eq := flagE_eval P N a σ q
  obtain ⟨s1, x1, o1, d1, f1⟩ := runB W N σ sb 4 (.mul (flagE P a σ.length r) (flagE P a σ.length q)) s
    hsb (by omega) (by omega) hI (by
      apply lt_of_lt_of_le _ hBW
      simp only [lm, max_lt_iff]
      refine ⟨?_, hfr, hfq⟩
      rw [er, eq]; split_ifs <;> omega)
  simp only [E.eval, er, eq] at d1
  have hI1 : InvB N σ s1 := InvB_mono hI (fun r' hr' => f1 r' (by omega) (by omega))
  rcases hres : r.resolve P N a (lin ((declAt P a).dimsN N) σ) σ with _ | w <;>
    rcases hres' : q.resolve P N a (lin ((declAt P a).dimsN N) σ) σ with _ | w'
  · rw [hres, hres'] at d1; simp at d1
    exact ⟨_, ex_seq x1 (ExecB.ifzZero _ _ _ _ _ d1 (emit3 W false false false s1)), by simp [o1],
      fun r' h1' h2 h3 h4 => f1 r' h1' h2⟩
  · rw [hres, hres'] at d1; simp at d1
    exact ⟨_, ex_seq x1 (ExecB.ifzZero _ _ _ _ _ d1 (emit3 W false false false s1)), by simp [o1],
      fun r' h1' h2 h3 h4 => f1 r' h1' h2⟩
  · rw [hres, hres'] at d1; simp at d1
    exact ⟨_, ex_seq x1 (ExecB.ifzZero _ _ _ _ _ d1 (emit3 W false false false s1)), by simp [o1],
      fun r' h1' h2 h3 h4 => f1 r' h1' h2⟩
  · rw [hres, hres'] at d1; simp at d1
    have hvr := bB_valE P N B hB a _ σ r w hres hr
    have hvq := bB_valE P N B hB a _ σ q w' hres' hq
    have evr := valE_eval P N a _ σ r w hres
    have evq := valE_eval P N a _ σ q w' hres'
    have lr := eval_le_lm N (valE P r) σ
    have lq := eval_le_lm N (valE P q) σ
    obtain ⟨s2, x2, o2, d2, f2⟩ := runB W N σ sb 5 (valE P r) s1 hsb (by omega) (by omega) hI1
      (lt_of_lt_of_le hvr hBW)
    have hI2 : InvB N σ s2 := InvB_mono hI1 (fun r' hr' => f2 r' (by omega) (by omega))
    obtain ⟨s3, x3, o3, d3, f3⟩ := runB W N σ sb 6 (valE P q) s2 hsb (by omega) (by omega) hI2
      (lt_of_lt_of_le hvq hBW)
    obtain ⟨s4, x4, o4, f4⟩ := printBin_spec W 5 sb (by omega) h4
      ⟨s3.regs, s3.out ++ [true, b2]⟩ (by
        show s3.regs 5 < 2 ^ W
        rw [f3 5 (by omega) (by omega), d2]; omega)
    obtain ⟨s5, x5, o5, f5⟩ := printBin_spec W 6 sb (by omega) h4 s4 (by
        rw [f4 6 (by omega)]; show s3.regs 6 < 2 ^ W; rw [d3]; omega)
    refine ⟨s5, ex_seq x1 (ExecB.ifzPos _ _ _ _ _ (by omega)
      (ex_seq x2 (ex_seq x3 (emit2 W true b2 _ s3 s5 (ex_seq x4 x5))))), ?_, ?_⟩
    · rw [o5, o4, f4 6 (by omega)]
      show s3.out ++ [true, b2] ++ encBin (s3.regs 5) ++ encBin (s3.regs 6) = _
      rw [f3 5 (by omega) (by omega), d2, d3, evr, evq, o3, o2, o1]
      simp
    · intro r' h1' h2 h3 h4'
      rw [f5 r' h1', f4 r' h1']
      show s3.regs r' = _
      rw [f3 r' h1' h4', f2 r' h1' h3, f1 r' h1' h2]
theorem bodyC_spec : ∀ (body : Body), (∀ e ∈ body.exprs, lm N σ e < B) →
    ∀ s : CState, InvB N σ s →
    ∃ s', ExecB W (bodyC P a σ.length sb body) s s' ∧
      s'.out = s.out ++ encodeGate (body.gate P N a (lin ((declAt P a).dimsN N) σ) σ) ∧
      ∀ r < sb, r ≠ 4 → r ≠ 5 → r ≠ 6 → s'.regs r = s.regs r
  | .const b, hex, s, hI => ⟨_, emit3 W false false b s, by simp [Body.gate, encodeGate],
      fun _ _ _ _ _ => rfl⟩
  | .not r, hex, s, hI => by
    have hr : ∀ e ∈ r.exprs, lm N σ e < B := hex
    have h1 := bB_one P N B hB
    have er := flagE_eval P N a σ r
    obtain ⟨s1, x1, o1, d1, f1⟩ := runB W N σ sb 4 (flagE P a σ.length r) s hsb (by omega) (by omega)
      hI (lt_of_lt_of_le (bB_flagE P N B hB a σ hσ r hr) hBW)
    rw [er] at d1
    have hI1 : InvB N σ s1 := InvB_mono hI (fun r' hr' => f1 r' (by omega) (by omega))
    rcases hres : r.resolve P N a (lin ((declAt P a).dimsN N) σ) σ with _ | w
    · rw [hres] at d1; simp at d1
      exact ⟨_, ex_seq x1 (ExecB.ifzZero _ _ _ _ _ d1 (emit3 W false false false s1)),
        by simp [o1, Body.gate, hres, encodeGate], fun r' h1' h2 h3 h4 => f1 r' h1' h2⟩
    · rw [hres] at d1; simp at d1
      have hvr := bB_valE P N B hB a _ σ r w hres hr
      have evr := valE_eval P N a _ σ r w hres
      have lr := eval_le_lm N (valE P r) σ
      obtain ⟨s2, x2, o2, d2, f2⟩ := runB W N σ sb 5 (valE P r) s1 hsb (by omega) (by omega) hI1
        (lt_of_lt_of_le hvr hBW)
      obtain ⟨s3, x3, o3, f3⟩ := printBin_spec W 5 sb (by omega) h4
        ⟨s2.regs, s2.out ++ [false, true]⟩ (by show s2.regs 5 < 2 ^ W; rw [d2]; omega)
      refine ⟨s3, ex_seq x1 (ExecB.ifzPos _ _ _ _ _ (by omega)
        (ex_seq x2 (emit2 W false true _ s2 s3 x3))), ?_, ?_⟩
      · rw [o3]
        show s2.out ++ [false, true] ++ encBin (s2.regs 5) = _
        rw [d2, evr, o2, o1]
        simp [Body.gate, hres, encodeGate]
      · intro r' h1' h2 h3 h4'
        rw [f3 r' h1']
        show s2.regs r' = _
        rw [f2 r' h1' h3, f1 r' h1' h2]
  | .and r q, hex, s, hI => by
    obtain ⟨s', x, o, f⟩ := bin_spec W N B P hB hBW h4 a σ hσ sb hsb r q false
      (fun e he => hex e (List.mem_append_left _ he)) (fun e he => hex e (List.mem_append_right _ he)) s hI
    refine ⟨s', x, ?_, f⟩
    rw [o]
    simp only [Body.gate]
    rcases r.resolve P N a (lin ((declAt P a).dimsN N) σ) σ with _ | w <;>
      rcases q.resolve P N a (lin ((declAt P a).dimsN N) σ) σ with _ | w' <;> simp [encodeGate]
  | .or r q, hex, s, hI => by
    obtain ⟨s', x, o, f⟩ := bin_spec W N B P hB hBW h4 a σ hσ sb hsb r q true
      (fun e he => hex e (List.mem_append_left _ he)) (fun e he => hex e (List.mem_append_right _ he)) s hI
    refine ⟨s', x, ?_, f⟩
    rw [o]
    simp only [Body.gate]
    rcases r.resolve P N a (lin ((declAt P a).dimsN N) σ) σ with _ | w <;>
      rcases q.resolve P N a (lin ((declAt P a).dimsN N) σ) σ with _ | w' <;> simp [encodeGate]
  | .ite e₁ e₂ t f, hex, s, hI => by
    have h1 := bB_one P N B hB
    have he1 := hex e₁ (by simp [Body.exprs])
    have he2 := hex e₂ (by simp [Body.exprs])
    obtain ⟨s1, x1, o1, d1, f1⟩ := runB W N σ sb 4 (.lt e₁ e₂ (.c 1) (.c 0)) s hsb (by omega)
      (by omega) hI (by
        apply lt_of_lt_of_le _ hBW
        simp only [lm, max_lt_iff]
        exact ⟨⟨he1, he2⟩, by split_ifs <;> omega⟩)
    have hI1 : InvB N σ s1 := InvB_mono hI (fun r' hr' => f1 r' (by omega) (by omega))
    simp only [E.eval] at d1
    by_cases hlt : e₁.eval N σ < e₂.eval N σ
    · rw [if_pos hlt] at d1
      obtain ⟨s2, x2, o2, f2⟩ := bodyC_spec t (fun e he => hex e (by
        simp only [Body.exprs, List.mem_cons, List.mem_append]; tauto)) s1 hI1
      refine ⟨s2, ex_seq x1 (ExecB.ifzPos _ _ _ _ _ (by omega) x2), ?_, ?_⟩
      · rw [o2, o1]; simp only [Body.gate, if_pos hlt]
      · intro r' h1' h2 h3 h4'; rw [f2 r' h1' h2 h3 h4', f1 r' h1' h2]
    · rw [if_neg hlt] at d1
      obtain ⟨s2, x2, o2, f2⟩ := bodyC_spec f (fun e he => hex e (by
        simp only [Body.exprs, List.mem_cons, List.mem_append]; tauto)) s1 hI1
      refine ⟨s2, ex_seq x1 (ExecB.ifzZero _ _ _ _ _ d1 x2), ?_, ?_⟩
      · rw [o2, o1]; simp only [Body.gate, if_neg hlt]
      · intro r' h1' h2 h3 h4'; rw [f2 r' h1' h2 h3 h4', f1 r' h1' h2]
end body
end CommutativeRankNC.Approximation.UC.PR
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace CommutativeRankNC.Approximation.UC.PR
open CommutativeRankNC.Approximation UC KarpLiptonOM QAlgorithms.LocalHamiltonian
def loopsC (sb : ℕ) (body : Cmd) : ℕ → List E → Cmd
  | _, [] => body
  | t, dim :: rest => .seq (compE 0 (fun _ => 8) dim (10 + 2 * t) sb)
      (.seq (clr (9 + 2 * t)) (forL (9 + 2 * t) (10 + 2 * t) (loopsC sb body (t + 1) rest)))
theorem loopsC_spec (W N B sb : ℕ) (hBW : B ≤ 2 ^ W) (body : Cmd) (D : List ℕ)
    (g : List ℕ → List Bool)
    (hbody : ∀ idx ∈ indices D, ∀ u, InvB N idx u → ∃ u', ExecB W body u u' ∧
      u'.out = u.out ++ g idx ∧ ∀ r < sb, r ≠ 4 → r ≠ 5 → r ≠ 6 → u'.regs r = u.regs r) :
    ∀ (rest : List E) (pre : List ℕ) (t : ℕ), pre.length = t → 9 + 2 * (t + rest.length) ≤ sb →
      (∀ e ∈ rest, lm N [] e < B) →
      (∀ idx' ∈ indices (rest.map (E.eval N [])), pre ++ idx' ∈ indices D) →
      ∀ s, InvB N pre s → ∃ s', ExecB W (loopsC sb body t rest) s s' ∧
        s'.out = s.out ++ (indices (rest.map (E.eval N []))).flatMap (fun idx' => g (pre ++ idx')) ∧
        ∀ r < 9 + 2 * t, r ≠ 4 → r ≠ 5 → r ≠ 6 → s'.regs r = s.regs r
  | [], pre, t, ht, hsb, hl, hpre, s, hI => by
    obtain ⟨u', x, o, f⟩ := hbody pre (by simpa using hpre [] (by simp [indices])) s hI
    exact ⟨u', x, by simp [indices, o], fun r hr h4 h5 h6 => f r (by simp at hsb; omega) h4 h5 h6⟩
  | dim :: rest, pre, t, ht, hsb, hl, hpre, s, hI => by
    rw [List.length_cons] at hsb
    have hdl := hl dim (by simp)
    have hDv := eval_le_lm N dim []
    obtain ⟨s1, x1, o1, d1, f1⟩ := runE W N sb (10 + 2 * t) (fun _ => 8) [] dim s (by omega)
      (by omega) (fun i => ⟨by omega, by omega⟩) hI.1 (fun i => by rw [List.getD_nil]; exact hI.2.1)
      (by omega)
    obtain ⟨s2, x2, r2, o2⟩ := clr_spec W (9 + 2 * t) s1
    have h2R : s2.regs (10 + 2 * t) = dim.eval N [] := by
      rw [r2, Function.update_of_ne (by omega), d1]
    have h2I : s2.regs (9 + 2 * t) = 0 := by rw [r2, Function.update_self]
    let Good : CState → Prop := fun u =>
      (∀ r < 9 + 2 * t, r ≠ 4 → r ≠ 5 → r ≠ 6 → u.regs r = s.regs r) ∧
      (0 < u.regs (10 + 2 * t) → u.regs (9 + 2 * t) + u.regs (10 + 2 * t) = dim.eval N [])
    let f : ℕ → List Bool := fun i =>
      (indices (rest.map (E.eval N []))).flatMap (fun idx' => g (pre ++ i :: idx'))
    have hbody' : ∀ u, Good u → 0 < u.regs (10 + 2 * t) → ∃ u', ExecB W (loopsC sb body (t + 1) rest) u u' ∧
        Good u' ∧ u'.regs (9 + 2 * t) = u.regs (9 + 2 * t) ∧
        u'.regs (10 + 2 * t) = u.regs (10 + 2 * t) ∧ u'.out = u.out ++ f (u.regs (9 + 2 * t)) := by
      intro u hu hpos
      have hi : u.regs (9 + 2 * t) < dim.eval N [] := by have := hu.2 hpos; omega
      have hInv : InvB N (pre ++ [u.regs (9 + 2 * t)]) u := by
        refine ⟨by rw [hu.1 0 (by omega) (by omega) (by omega) (by omega)]; exact hI.1,
          by rw [hu.1 8 (by omega) (by omega) (by omega) (by omega)]; exact hI.2.1, ?_⟩
        intro i hi'
        simp only [List.length_append, List.length_singleton] at hi'
        by_cases hit : i < t
        · rw [List.getD_append _ _ _ _ (by omega), hu.1 _ (by omega) (by omega) (by omega) (by omega)]
          exact hI.2.2 i (by omega)
        · have : i = t := by omega
          subst this
          rw [List.getD_append_right _ _ _ _ (by omega), ht, Nat.sub_self]; rfl
      obtain ⟨u', x, o, fr⟩ := loopsC_spec W N B sb hBW body D g hbody rest
        (pre ++ [u.regs (9 + 2 * t)]) (t + 1) (by simp [ht]) (by omega)
        (fun e he => hl e (by simp [he]))
        (fun idx' hidx' => by
          rw [List.append_assoc, List.singleton_append]
          apply hpre
          simp only [List.map_cons, indices, List.mem_flatMap, List.mem_range, List.mem_map]
          exact ⟨_, hi, idx', hidx', rfl⟩) u hInv
      refine ⟨u', x, ⟨fun r hr h4 h5 h6 => ?_, ?_⟩, fr _ (by omega) (by omega) (by omega) (by omega),
        fr _ (by omega) (by omega) (by omega) (by omega), ?_⟩
      · rw [fr r (by omega) h4 h5 h6]; exact hu.1 r hr h4 h5 h6
      · rw [fr (9 + 2 * t) (by omega) (by omega) (by omega) (by omega),
          fr (10 + 2 * t) (by omega) (by omega) (by omega) (by omega)]
        exact hu.2
      · rw [o]; simp [f]
    have hG : ∀ u, Good u → Good ⟨Function.update (Function.update u.regs (9 + 2 * t)
        (u.regs (9 + 2 * t) + 1)) (10 + 2 * t) (u.regs (10 + 2 * t) - 1), u.out⟩ := by
      intro u hu
      refine ⟨fun r hr h4 h5 h6 => ?_, fun hpos => ?_⟩
      · show Function.update (Function.update u.regs (9 + 2 * t) (u.regs (9 + 2 * t) + 1)) (10 + 2 * t)
          (u.regs (10 + 2 * t) - 1) r = _
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hu.1 r hr h4 h5 h6
      · change 0 < Function.update (Function.update u.regs (9 + 2 * t) (u.regs (9 + 2 * t) + 1))
          (10 + 2 * t) (u.regs (10 + 2 * t) - 1) (10 + 2 * t) at hpos
        show Function.update (Function.update u.regs (9 + 2 * t) (u.regs (9 + 2 * t) + 1)) (10 + 2 * t)
          (u.regs (10 + 2 * t) - 1) (9 + 2 * t) + Function.update (Function.update u.regs (9 + 2 * t)
          (u.regs (9 + 2 * t) + 1)) (10 + 2 * t) (u.regs (10 + 2 * t) - 1) (10 + 2 * t) = _
        rw [Function.update_self] at hpos
        rw [Function.update_self, Function.update_of_ne (by omega), Function.update_self]
        have := hu.2 (by omega)
        omega
    have hG2 : Good s2 := by
      refine ⟨fun r hr h4 h5 h6 => ?_, fun _ => by rw [h2I, h2R]; simp⟩
      rw [r2, Function.update_of_ne (by omega), f1 r (by omega) (by omega)]
    obtain ⟨s3, x3, g3, o3, -, -⟩ := forL_spec W (9 + 2 * t) (10 + 2 * t) (by omega) _ Good f hbody' hG
      (dim.eval N []) s2 h2R hG2 (by rw [h2I]; omega)
    refine ⟨s3, ex_seq x1 (ex_seq x2 x3), ?_, fun r hr h4 h5 h6 => g3.1 r hr h4 h5 h6⟩
    rw [o3, h2I, o2, o1, ← List.range_eq_range']
    simp only [List.map_cons, indices, List.flatMap_assoc, List.flatMap_map, f]
def seqC : List Cmd → Cmd
  | [] => .skip
  | c :: cs => .seq c (seqC cs)
theorem seqC_spec {α : Type} (W : ℕ) (Inv : CState → Prop) (c : α → Cmd) (o : α → List Bool) :
    ∀ (l : List α), (∀ x ∈ l, ∀ s, Inv s → ∃ s', ExecB W (c x) s s' ∧ Inv s' ∧ s'.out = s.out ++ o x) →
    ∀ s, Inv s → ∃ s', ExecB W (seqC (l.map c)) s s' ∧ Inv s' ∧ s'.out = s.out ++ l.flatMap o
  | [], _, s, hs => ⟨s, .skip s, hs, by simp⟩
  | x :: l, h, s, hs => by
    obtain ⟨s1, x1, i1, o1⟩ := h x (by simp) s hs
    obtain ⟨s2, x2, i2, o2⟩ := seqC_spec W Inv c o l (fun y hy => h y (by simp [hy])) s1 i1
    exact ⟨s2, ex_seq x1 x2, i2, by rw [o2, o1]; simp⟩
def declC (P : Prog) (sb a : ℕ) (d : Decl) : Cmd :=
  loopsC sb (bodyC P a d.dims.length sb d.body) 0 d.dims
theorem declC_spec (W N B : ℕ) (P : Prog) (hB : BoundedBy P N B) (hBW : B ≤ 2 ^ W) (h4 : 4 ≤ 2 ^ W)
    (sb a : ℕ) (ha : a < P.decls.length) (hsb : 9 + 2 * (P.decls[a]).dims.length ≤ sb)
    (s : CState) (h0 : s.regs 0 = N) (h8 : s.regs 8 = 0) :
    ∃ s', ExecB W (declC P sb a P.decls[a]) s s' ∧
      s'.out = s.out ++ (indices ((P.decls[a]).dimsN N)).flatMap (fun idx =>
        encodeGate ((P.decls[a]).body.gate P N a (lin ((P.decls[a]).dimsN N) idx) idx)) ∧
      ∀ r < 9, r ≠ 4 → r ≠ 5 → r ≠ 6 → s'.regs r = s.regs r := by
  have hdm : P.decls[a] ∈ P.decls := List.getElem_mem ha
  have hda : declAt P a = P.decls[a] := declAt_eq P a _ (List.getElem?_eq_getElem ha)
  have hbody : ∀ idx ∈ indices ((P.decls[a]).dimsN N), ∀ u, InvB N idx u → ∃ u',
      ExecB W (bodyC P a (P.decls[a]).dims.length sb (P.decls[a]).body) u u' ∧
      u'.out = u.out ++ encodeGate ((P.decls[a]).body.gate P N a (lin ((P.decls[a]).dimsN N) idx) idx) ∧
      ∀ r < sb, r ≠ 4 → r ≠ 5 → r ≠ 6 → u'.regs r = u.regs r := by
    intro idx hidx u hu
    have hlen : idx.length = (P.decls[a]).dims.length := by
      have := (mem_indices _ _ hidx).length_eq; simpa [Decl.dimsN] using this
    have := bodyC_spec W N B P hB hBW h4 a idx (by rw [hda]; exact hidx) sb (by rw [hlen]; exact hsb)
      (P.decls[a]).body (fun e he => lt_of_le_of_lt (lm_le_maxv N e idx) (hB.2.2.2 _ hdm idx hidx e he))
      u hu
    rw [hlen, hda] at this
    exact this
  obtain ⟨s', x, o, f⟩ := loopsC_spec W N B sb hBW _ ((P.decls[a]).dimsN N) _ hbody (P.decls[a]).dims
    [] 0 rfl (by simpa using hsb) (fun e he => lt_of_le_of_lt (lm_le_maxv N e []) (hB.2.1 _ hdm e he))
    (fun idx' h => by simpa [Decl.dimsN] using h) s ⟨h0, h8, by simp⟩
  exact ⟨s', x, by rw [o]; simp [Decl.dimsN], f⟩
def gatesC (P : Prog) (sb : ℕ) : Cmd := seqC ((P.decls.zipIdx).map (fun da => declC P sb da.2 da.1))
theorem gatesC_spec (W N B : ℕ) (P : Prog) (hB : BoundedBy P N B) (hBW : B ≤ 2 ^ W) (h4 : 4 ≤ 2 ^ W)
    (sb : ℕ) (hsb : ∀ d ∈ P.decls, 9 + 2 * d.dims.length ≤ sb)
    (s : CState) (h0 : s.regs 0 = N) (h8 : s.regs 8 = 0) :
    ∃ s', ExecB W (gatesC P sb) s s' ∧ s'.out = s.out ++ (gatesN P N).flatMap encodeGate ∧
      ∀ r < 9, r ≠ 4 → r ≠ 5 → r ≠ 6 → s'.regs r = s.regs r := by
  let Inv : CState → Prop := fun u => ∀ r < 9, r ≠ 4 → r ≠ 5 → r ≠ 6 → u.regs r = s.regs r
  let o : Decl × ℕ → List Bool := fun da => (indices (da.1.dimsN N)).flatMap (fun idx =>
    encodeGate (da.1.body.gate P N da.2 (lin (da.1.dimsN N) idx) idx))
  obtain ⟨s', x, i', o'⟩ := seqC_spec W Inv (fun da => declC P sb da.2 da.1) o P.decls.zipIdx (by
    rintro ⟨d, a⟩ hx u hu
    obtain ⟨-, ha, hd⟩ := List.mem_zipIdx hx
    simp only [Nat.sub_zero, zero_add] at hd ha
    rw [hd]
    obtain ⟨u', y, p, q⟩ := declC_spec W N B P hB hBW h4 sb a ha (hsb _ (List.getElem_mem ha)) u
      (by rw [hu 0 (by omega) (by omega) (by omega) (by omega)]; exact h0)
      (by rw [hu 8 (by omega) (by omega) (by omega) (by omega)]; exact h8)
    exact ⟨u', y, fun r hr h4' h5 h6 => by rw [q r hr h4' h5 h6]; exact hu r hr h4' h5 h6, p⟩)
    s (fun _ _ _ _ _ => rfl)
  refine ⟨s', x, ?_, i'⟩
  rw [o', gatesN, List.flatMap_assoc]
  congr 1
  apply List.flatMap_congr
  intro da _
  simp only [o, List.flatMap_map]
end CommutativeRankNC.Approximation.UC.PR
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace CommutativeRankNC.Approximation.UC.PR
open CommutativeRankNC.Approximation UC KarpLiptonOM QAlgorithms.LocalHamiltonian
def Kp (P : Prog) : ℕ := (P.decls.map (fun d => d.dims.length)).sum
def sbP (P : Prog) : ℕ := 9 + 2 * Kp P
def Lexp (P : Prog) : E :=
  match P.decls[P.out]? with
  | none => .c 0
  | some d => sizeE d
def GpE (P : Prog) : E := .add (sumE (P.decls.map sizeE)) (.c 1)
def wE (P : Prog) : E := .add (offE P P.out) (.v 0)
def vrJ (i : ℕ) : ℕ := if i = 0 then 1 else 8
def jbody (P : Prog) : Cmd :=
  .seq (printBin 3 (sbP P)) (.seq (gatesC P (sbP P)) (.seq (.emit true) (.seq (.emit true)
    (.seq (compE 0 vrJ (wE P) 7 (sbP P)) (.seq (printBin 7 (sbP P)) (printBin 7 (sbP P)))))))
def printer (P : Prog) : Cmd :=
  .seq (printBin 0 (sbP P)) (.seq (compE 0 (fun _ => 8) (Lexp P) 7 (sbP P))
    (.seq (printBin 7 (sbP P)) (.seq (compE 0 (fun _ => 8) (GpE P) 3 (sbP P))
      (.seq (compE 0 (fun _ => 8) (Lexp P) 2 (sbP P)) (.seq (clr 1) (forL 1 2 (jbody P)))))))
theorem sbP_ge (P : Prog) : ∀ d ∈ P.decls, 9 + 2 * d.dims.length ≤ sbP P := by
  intro d hd
  have : d.dims.length ≤ Kp P := List.le_sum_of_mem (List.mem_map.2 ⟨d, hd, rfl⟩)
  unfold sbP; omega
theorem Lexp_eval (P : Prog) (N : ℕ) (σ : List ℕ) : (Lexp P).eval N σ = outSize P N := by
  unfold Lexp outSize
  rcases hd : P.decls[P.out]? with _ | d
  · rfl
  · exact sizeE_eval N σ d
theorem sum_sizes (P : Prog) (N : ℕ) (σ : List ℕ) :
    ((P.decls.map sizeE).map (E.eval N σ)).sum = (gatesN P N).length := by
  rw [gatesN_length, List.map_map]
  have : (P.decls.map (E.eval N σ ∘ sizeE)) = P.decls.map (Decl.sizeN · N) :=
    List.map_congr_left (fun d _ => sizeE_eval N σ d)
  rw [this]; simp [offN]
section main
variable (W N B : ℕ) (P : Prog) (hB : BoundedBy P N B) (hBW : B ≤ 2 ^ W) (h4 : 4 ≤ 2 ^ W)
include hB hBW h4
theorem Lexp_lm (σ : List ℕ) : lm N σ (Lexp P) < 2 ^ W := by
  apply lt_of_lt_of_le _ hBW
  unfold Lexp
  split
  · simp [lm]; have := bB_one P N B hB; omega
  · next d hd => exact bB_sizeE P N B hB d (List.mem_of_getElem? hd) σ
theorem printer_spec : ∃ s, ExecB W (printer P) (initState N) s ∧
    s.out = encodeCircuit (circuitOf P N) := by
  have h1 := bB_one P N B hB
  have hN := bB_N P N B hB
  have hG := hB.1
  have hsb : 9 ≤ sbP P := by unfold sbP; omega
  have hL := outSize_le P N
  obtain ⟨s1, x1, o1, f1⟩ := printBin_spec W 0 (sbP P) (by omega) h4 (initState N)
    (by show (if (0:ℕ) = 0 then N else 0) < 2 ^ W; simp; omega)
  have i0 : ∀ r, r < sbP P → s1.regs r = if r = 0 then N else 0 := fun r hr => f1 r hr
  have s10 : s1.regs 0 = N := by rw [i0 0 (by omega)]; simp
  have s18 : s1.regs 8 = 0 := by rw [i0 8 (by omega)]; simp
  obtain ⟨s2, x2, o2, d2, f2⟩ := runE W N (sbP P) 7 (fun _ => 8) [] (Lexp P) s1 (by omega) (by omega)
    (fun i => ⟨by omega, by omega⟩) s10 (fun i => by rw [List.getD_nil]; exact s18) (Lexp_lm W N B P hB hBW h4 [])
  rw [Lexp_eval] at d2
  obtain ⟨s3, x3, o3, f3⟩ := printBin_spec W 7 (sbP P) (by omega) h4 s2 (by rw [d2]; omega)
  have hGp : lm N [] (GpE P) < 2 ^ W := by
    apply lt_of_lt_of_le _ hBW
    simp only [GpE, lm, max_lt_iff, E.eval, sumE_eval, sum_sizes]
    refine ⟨by omega, sumE_lm N B [] (by omega) _ ?_ (by rw [sum_sizes]; omega), h1⟩
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    exact bB_sizeE P N B hB d hd []
  have s38 : s3.regs 8 = 0 := by rw [f3 8 (by omega), f2 8 (by omega) (by omega)]; exact s18
  have s30 : s3.regs 0 = N := by rw [f3 0 (by omega), f2 0 (by omega) (by omega)]; exact s10
  obtain ⟨s4, x4, o4, d4, f4⟩ := runE W N (sbP P) 3 (fun _ => 8) [] (GpE P) s3 (by omega) (by omega)
    (fun i => ⟨by omega, by omega⟩) s30 (fun i => by rw [List.getD_nil]; exact s38) hGp
  simp only [GpE, E.eval, sumE_eval, sum_sizes] at d4
  obtain ⟨s5, x5, o5, d5, f5⟩ := runE W N (sbP P) 2 (fun _ => 8) [] (Lexp P) s4 (by omega) (by omega)
    (fun i => ⟨by omega, by omega⟩) (by rw [f4 0 (by omega) (by omega)]; exact s30)
    (fun i => by rw [List.getD_nil, f4 8 (by omega) (by omega)]; exact s38) (Lexp_lm W N B P hB hBW h4 [])
  rw [Lexp_eval] at d5
  obtain ⟨s6, x6, r6, o6⟩ := clr_spec W 1 s5
  let Good : CState → Prop := fun u => u.regs 0 = N ∧ u.regs 8 = 0 ∧
    u.regs 3 = (gatesN P N).length + 1 ∧ (0 < u.regs 2 → u.regs 1 + u.regs 2 = outSize P N)
  let f : ℕ → List Bool := fun j => encBin ((gatesN P N).length + 1) ++
    ((gatesN P N).flatMap encodeGate ++
      ([true, true] ++ encBin (offN P N P.out + j) ++ encBin (offN P N P.out + j)))
  have hbody : ∀ u, Good u → 0 < u.regs 2 → ∃ u', ExecB W (jbody P) u u' ∧ Good u' ∧
      u'.regs 1 = u.regs 1 ∧ u'.regs 2 = u.regs 2 ∧ u'.out = u.out ++ f (u.regs 1) := by
    intro u hu hpos
    have hj : u.regs 1 < outSize P N := by have := hu.2.2.2 hpos; omega
    obtain ⟨v1, y1, p1, g1⟩ := printBin_spec W 3 (sbP P) (by omega) h4 u (by rw [hu.2.2.1]; omega)
    obtain ⟨v2, y2, p2, g2⟩ := gatesC_spec W N B P hB hBW h4 (sbP P) (sbP_ge P) v1
      (by rw [g1 0 (by omega)]; exact hu.1) (by rw [g1 8 (by omega)]; exact hu.2.1)
    have hw : lm N [u.regs 1] (wE P) < 2 ^ W := by
      apply lt_of_lt_of_le _ hBW
      unfold outSize at hj
      rcases hd : P.decls[P.out]? with _ | d
      · rw [hd] at hj; simp at hj
      · rw [hd] at hj
        obtain ⟨hb, hd'⟩ := List.getElem?_eq_some_iff.1 hd
        have := offN_size_le P N P.out hb
        rw [hd'] at this
        simp only at hj
        simp only [wE, lm, max_lt_iff, E.eval, offE_eval, List.getD_cons_zero]
        exact ⟨by omega, bB_offE P N B hB P.out _, by omega⟩
    have v28 : (⟨v2.regs, v2.out ++ [true, true]⟩ : CState).regs 8 = 0 := by
      show v2.regs 8 = 0
      rw [g2 8 (by omega) (by omega) (by omega) (by omega), g1 8 (by omega)]; exact hu.2.1
    have v21 : v2.regs 1 = u.regs 1 := by
      rw [g2 1 (by omega) (by omega) (by omega) (by omega), g1 1 (by omega)]
    obtain ⟨v3, y3, p3, d3, g3⟩ := runE W N (sbP P) 7 vrJ [u.regs 1] (wE P)
      ⟨v2.regs, v2.out ++ [true, true]⟩ (by omega) (by omega)
      (fun i => by unfold vrJ; split_ifs <;> omega)
      (by show v2.regs 0 = N; rw [g2 0 (by omega) (by omega) (by omega) (by omega), g1 0 (by omega)];
          exact hu.1)
      (fun i => by
        unfold vrJ
        split_ifs with hi
        · subst hi; show v2.regs 1 = _; rw [v21]; rfl
        · rw [v28]; rcases i with _ | i
          · exact absurd rfl hi
          · simp)
      hw
    simp only [wE, E.eval, offE_eval, List.getD_cons_zero] at d3
    obtain ⟨v4, y4, p4, g4⟩ := printBin_spec W 7 (sbP P) (by omega) h4 v3 (by
      rw [d3]
      unfold outSize at hj
      rcases hd : P.decls[P.out]? with _ | d
      · rw [hd] at hj; simp at hj
      · rw [hd] at hj
        obtain ⟨hb, hd'⟩ := List.getElem?_eq_some_iff.1 hd
        have := offN_size_le P N P.out hb
        rw [hd'] at this
        simp only at hj
        omega)
    obtain ⟨v5, y5, p5, g5⟩ := printBin_spec W 7 (sbP P) (by omega) h4 v4 (by
      rw [g4 7 (by omega), d3]
      unfold outSize at hj
      rcases hd : P.decls[P.out]? with _ | d
      · rw [hd] at hj; simp at hj
      · rw [hd] at hj
        obtain ⟨hb, hd'⟩ := List.getElem?_eq_some_iff.1 hd
        have := offN_size_le P N P.out hb
        rw [hd'] at this
        simp only at hj
        omega)
    have fr : ∀ r, r < 9 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → v5.regs r = u.regs r := by
      intro r hr h4' h5 h6 h7
      rw [g5 r (by omega), g4 r (by omega), g3 r (by omega) h7]
      show v2.regs r = _
      rw [g2 r hr h4' h5 h6, g1 r (by omega)]
    refine ⟨v5, ex_seq y1 (ex_seq y2 (emit2 W true true _ v2 v5 (ex_seq y3 (ex_seq y4 y5)))),
      ⟨by rw [fr 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hu.1,
       by rw [fr 8 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hu.2.1,
       by rw [fr 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hu.2.2.1,
       by rw [fr 1 (by omega) (by omega) (by omega) (by omega) (by omega),
         fr 2 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hu.2.2.2⟩,
      fr 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      fr 2 (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
    rw [p5, p4, g4 7 (by omega), d3, p3]
    show v2.out ++ [true, true] ++ _ ++ _ = _
    rw [p2, p1, hu.2.2.1]
    simp [f]
  have hGood : ∀ u, Good u → Good ⟨Function.update (Function.update u.regs 1 (u.regs 1 + 1)) 2
      (u.regs 2 - 1), u.out⟩ := by
    intro u hu
    refine ⟨?_, ?_, ?_, fun hpos => ?_⟩
    · show Function.update (Function.update u.regs 1 (u.regs 1 + 1)) 2 (u.regs 2 - 1) 0 = N
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hu.1
    · show Function.update (Function.update u.regs 1 (u.regs 1 + 1)) 2 (u.regs 2 - 1) 8 = 0
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hu.2.1
    · show Function.update (Function.update u.regs 1 (u.regs 1 + 1)) 2 (u.regs 2 - 1) 3 = _
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hu.2.2.1
    · change 0 < Function.update (Function.update u.regs 1 (u.regs 1 + 1)) 2 (u.regs 2 - 1) 2 at hpos
      show Function.update (Function.update u.regs 1 (u.regs 1 + 1)) 2 (u.regs 2 - 1) 1 +
        Function.update (Function.update u.regs 1 (u.regs 1 + 1)) 2 (u.regs 2 - 1) 2 = _
      rw [Function.update_self] at hpos
      rw [Function.update_self, Function.update_of_ne (by omega), Function.update_self]
      have := hu.2.2.2 (by omega)
      omega
  have h6 : ∀ r, r ≠ 1 → s6.regs r = s5.regs r := fun r hr => by rw [r6, Function.update_of_ne hr]
  have hG6 : Good s6 := by
    refine ⟨?_, ?_, ?_, fun _ => ?_⟩
    · rw [h6 0 (by omega), f5 0 (by omega) (by omega), f4 0 (by omega) (by omega)]; exact s30
    · rw [h6 8 (by omega), f5 8 (by omega) (by omega), f4 8 (by omega) (by omega)]; exact s38
    · rw [h6 3 (by omega), f5 3 (by omega) (by omega), d4]
    · rw [h6 2 (by omega), d5, r6, Function.update_self]; simp
  obtain ⟨s7, x7, -, o7, -, -⟩ := forL_spec W 1 2 (by omega) (jbody P) Good f hbody hGood
    (outSize P N) s6 (by rw [h6 2 (by omega), d5]) hG6 (by rw [r6, Function.update_self]; omega)
  refine ⟨s7, ex_seq x1 (ex_seq x2 (ex_seq x3 (ex_seq x4 (ex_seq x5 (ex_seq x6 x7))))), ?_⟩
  rw [o7, r6, Function.update_self, o6, o5, o4, o3, o2, o1, d2, encode_circuitOf,
    ← List.range_eq_range']
  simp [initState, f]
end main
theorem adl_nc_gen (P : Prog) (e c C : ℕ) (hC : 0 < C)
    (hb : ∀ N, BoundedBy P N ((N + 2) ^ c))
    (hd : ∀ N, circuitDepth (circuitOf P N) ≤ C * logBound N ^ e) :
    BooleanNC e (circuitOf P) := by
  obtain ⟨M, c', hc', hM⟩ := cm_compile (printer P)
  refine ⟨⟨M, c' * (c + 1), by positivity, fun N => ?_⟩, ⟨C, 2 * c, hC, fun N => ⟨?_, hd N⟩⟩⟩
  · have hL : 1 ≤ logBound N := by unfold logBound; omega
    have hlog : N + 2 < 2 ^ logBound N := Nat.lt_log2_self
    set W := (c + 1) * logBound N - 1 with hWdef
    have hW1 : W + 1 = (c + 1) * logBound N := by
      have : 1 ≤ (c + 1) * logBound N := le_trans hL (Nat.le_mul_of_pos_left _ (by omega))
      omega
    have hcW : c * logBound N ≤ W := by
      have : (c + 1) * logBound N = c * logBound N + logBound N := by ring
      omega
    have hBW : (N + 2) ^ c ≤ 2 ^ W := by
      calc (N + 2) ^ c ≤ (2 ^ logBound N) ^ c := Nat.pow_le_pow_left hlog.le c
        _ = 2 ^ (c * logBound N) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hcW
    have hB := hb N
    have h3 : 3 ≤ 2 ^ W := by have := hB.1; omega
    have h4 : 4 ≤ 2 ^ W := by
      rcases Nat.lt_or_ge W 2 with hW | hW
      · interval_cases W <;> simp at h3
      · calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    obtain ⟨s, hs, hout⟩ := printer_spec W N _ P hB hBW h4
    have := hM N W s (by have := hB.1; omega) hs
    rw [hout, hW1] at this
    rwa [show c' * ((c + 1) * logBound N) = c' * (c + 1) * logBound N by ring] at this
  · rw [circuitSize_circuitOf]
    have hB := (hb N).1
    have hL := outSize_le P N
    calc outSize P N * ((gatesN P N).length + 2) ≤ (N + 2) ^ c * (N + 2) ^ c :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = (N + 2) ^ (2 * c) := by rw [← pow_add, two_mul]
      _ ≤ C * (N + 2) ^ (2 * c) := Nat.le_mul_of_pos_left _ hC
theorem adl_nc_proof (P : Prog) (c C : ℕ) (hC : 0 < C)
    (hb : ∀ N, BoundedBy P N ((N + 2) ^ c))
    (hd : ∀ N, circuitDepth (circuitOf P N) ≤ C * logBound N ^ 3) :
    BooleanNC 3 (circuitOf P) :=
  adl_nc_gen P 3 c C hC hb hd
end CommutativeRankNC.Approximation.UC.PR
end
section
namespace CommutativeRankNC.Approximation.UC
open KarpLiptonOM
theorem adl_nc (P : Prog) (c C : ℕ) (hC : 0 < C)
    (hb : ∀ N, BoundedBy P N ((N + 2) ^ c))
    (hd : ∀ N, circuitDepth (circuitOf P N) ≤ C * logBound N ^ 3) :
    BooleanNC 3 (circuitOf P)  :=
  @CommutativeRankNC.Approximation.UC.PR.adl_nc_proof P c C hC hb hd
end CommutativeRankNC.Approximation.UC
end


