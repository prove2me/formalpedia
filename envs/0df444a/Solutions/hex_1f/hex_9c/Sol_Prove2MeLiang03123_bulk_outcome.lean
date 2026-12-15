-- Prove2me | solution 1 for Prove2MeLiang03123.bulk_outcome
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:17:27.615066+00:00
-- url     : https://prove2.me/submissions/947109e4-4940-45a5-afdf-277cb2253f7b

import Definitions.hex_30.hex_88.Def_Prove2MeLiang03123

open Prove2MeLiang03123

open scoped BigOperators

namespace M124H

def TB : ℕ := 1675709365210041354513019433251616457076093547058877117685601182760784713490198721670246236686701276810719564876438414963166711239004401581056143381826439039873410593876015885504343524831092999711035075236439370404905932030225751956070596765367689895233801678744640937404381791468287097399088274245467741146638607217187219866729622138299270208791084723302225213749381132136584789975068766599546076166315569501881102549070638601760221132999894940353408488456434766204615469826339973197853267955656619302914364826741082594320796208533432671236717785523645463701842329843863421165127563164160907711294414028785475012062131623954582860306026982732089450206394186830233369893284153310343428506728120600029112143359187109969493958004210986176634504578075459099783697774243234644834174911205872243883639169572457871593684792709895901155535994466059530342135126074237445080156475444809450335970293677471871961026977522502070735692900425896182192995696675137998994537453898970185144751669519639156346537253822044786952174149449964657623850300720458509800738460147461178579700918368777566053901132833096389407480894305848097318576649370945624730139434786441581946892705307890316318405286604256261778066561613833422722865521339793746615245070485238029478383596210958051497745289328286179683148114725536173411293580490599966232163752914397592647529064962153873581750912831642353419092832382827874946816586291728880744043380963467301679533850056761146608361488384358320891758946630805977027263511264365139369819424942022455949808167284400338750130415847484644291961057523683114807448039539239105130062950974075372299213701104048412060370792284123392855686150398246123920149594732054909747886396464544315667865258020765424741428933040114362079482825848548126511970816097338532442891717814928366944318445909087874859887210381135233818366279754906202574124626479004784354396148963483179870241603572964494794650431453865782319969535126450440163778481017897460251442279387518795926472275772126220175754278030161653517313656088806417273557776808648631190567424187219042110340948601684386213538836501086582593516790251507347219203963883141731378319077089827520362382370684822357053388386935053314845059668766380427362660677495452975526223944211837668254595327336793740088505342988303992695112742798454727636700382272726105839015306504814260674132255009434625857675661249395596349406003857260501166996721635539326432716980602426021185755149375862212720919887578618650176139099353002859247792294409879071692230432681143855648053531166659950231143163587622369816989425150636194013099531907767840488014848154420701350266107123107082

def red (x y : ℕ) : ℕ × ℕ :=
  let s := if 19 ≤ min x y then (min x y - 19) / 7 * 7 else 0
  (if y - s + 6 ≤ x - s then y - s + 6 + (x - y - 6) % 7 else x - s,
   if x - s + 6 ≤ y - s then x - s + 6 + (y - x - 6) % 7 else y - s)

def L (a b x y : ℕ) : Bool :=
  TB.testBit (((a * 3 + b) * 38 + (red x y).1) * 38 + (red x y).2)

lemma red_shift (x y : ℕ) (hx : 19 ≤ x) (hy : 19 ≤ y) : red (x + 7) (y + 7) = red x y := by
  simp only [red, Prod.mk.injEq]
  constructor <;> split_ifs <;> omega

lemma red_shiftY (x y : ℕ) (h : x + 6 ≤ y) : red x (y + 7) = red x y := by
  simp only [red, Prod.mk.injEq]
  constructor <;> split_ifs <;> omega

lemma red_shiftX (x y : ℕ) (h : y + 6 ≤ x) : red (x + 7) y = red x y := by
  simp only [red, Prod.mk.injEq]
  constructor <;> split_ifs <;> omega

lemma L_shift (a b x y : ℕ) (hx : 19 ≤ x) (hy : 19 ≤ y) : L a b (x + 7) (y + 7) = L a b x y := by
  unfold L; rw [red_shift x y hx hy]

lemma L_shiftY (a b x y : ℕ) (h : x + 6 ≤ y) : L a b x (y + 7) = L a b x y := by
  unfold L; rw [red_shiftY x y h]

lemma L_shiftX (a b x y : ℕ) (h : y + 6 ≤ x) : L a b (x + 7) y = L a b x y := by
  unfold L; rw [red_shiftX x y h]

def mv (h : ℕ) : List ℕ :=
  (if h = 1 ∨ h = 2 ∨ h = 4 then [0] else []) ++ (if 1 < h then [h - 1] else []) ++
  (if 3 < h then [h - 3] else []) ++ (if 4 < h then [h - 4] else [])

lemma allowed_iff (h h' : ℕ) : Allowed h h' ↔ h' ∈ mv h := by
  unfold Allowed mv
  simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton]
  omega

lemma mv_bound {h h' : ℕ} (hm : h' ∈ mv h) : h' < h ∧ h ≤ h' + 4 := by
  unfold mv at hm
  simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hm
  omega

lemma mv_ge5 (h : ℕ) (hh : 5 ≤ h) : mv h = [h - 1, h - 3, h - 4] := by
  unfold mv
  rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  rfl

lemma mv_shift (h : ℕ) (hh : 5 ≤ h) : mv (h + 7) = (mv h).map (· + 7) := by
  rw [mv_ge5 _ hh, mv_ge5 _ (by omega)]
  show [h + 7 - 1, h + 7 - 3, h + 7 - 4] = [h - 1 + 7, h - 3 + 7, h - 4 + 7]
  rw [show h + 7 - 1 = h - 1 + 7 by omega, show h + 7 - 3 = h - 3 + 7 by omega,
    show h + 7 - 4 = h - 4 + 7 by omega]

def succ (a b x y : ℕ) : List (List ℕ) :=
  (mv a).map (fun a' => [a', b, x, y]) ++ (mv b).map (fun b' => [a, b', x, y]) ++
  (mv x).map (fun x' => [a, b, x', y]) ++ (mv y).map (fun y' => [a, b, x, y'])

lemma mem_succ {a b x y : ℕ} {Q : List ℕ} : Q ∈ succ a b x y ↔
    (∃ a' ∈ mv a, Q = [a', b, x, y]) ∨ (∃ b' ∈ mv b, Q = [a, b', x, y]) ∨
    (∃ x' ∈ mv x, Q = [a, b, x', y]) ∨ (∃ y' ∈ mv y, Q = [a, b, x, y']) := by
  simp only [succ, List.mem_append, List.mem_map]
  constructor
  · rintro (((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨u, hu, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu, rfl⟩))
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨u, hu, rfl⟩))
    · exact Or.inl (Or.inr ⟨u, hu, rfl⟩)
    · exact Or.inr ⟨u, hu, rfl⟩

lemma step_iff (a b x y : ℕ) (Q : List ℕ) : Step [a, b, x, y] Q ↔ Q ∈ succ a b x y := by
  rw [mem_succ]
  constructor
  · rintro ⟨l, r, h, h', hP, rfl, hA⟩
    rw [allowed_iff] at hA
    rcases l with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, l⟩⟩⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      exact Or.inl ⟨h', hA, rfl⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hP
      obtain ⟨rfl, rfl, rfl⟩ := hP
      exact Or.inr (Or.inl ⟨h', hA, rfl⟩)
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hP
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hP
      exact Or.inr (Or.inr (Or.inl ⟨h', hA, rfl⟩))
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hP
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hP
      exact Or.inr (Or.inr (Or.inr ⟨h', hA, rfl⟩))
    · simp at hP
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨[], [b, x, y], a, u, rfl, rfl, (allowed_iff _ _).2 hu⟩
    · exact ⟨[a], [x, y], b, u, rfl, rfl, (allowed_iff _ _).2 hu⟩
    · exact ⟨[a, b], [y], x, u, rfl, rfl, (allowed_iff _ _).2 hu⟩
    · exact ⟨[a, b, x], [], y, u, rfl, rfl, (allowed_iff _ _).2 hu⟩

def Lq : List ℕ → Bool
  | [a, b, x, y] => L a b x y
  | _ => false

def C (a b x y : ℕ) : Bool :=
  L a b x y == (!(succ a b x y).isEmpty && (succ a b x y).all (fun Q => !Lq Q))

def sh (dx dy : ℕ) : List ℕ → List ℕ
  | [a, b, x, y] => [a, b, x + dx, y + dy]
  | Q => Q

lemma all_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    simp only [List.all_cons]
    rw [h z (by simp), ih (fun w hw => h w (by simp [hw]))]

lemma C_shift (a b x y : ℕ) (hx : 23 ≤ x) (hy : 23 ≤ y) : C a b (x + 7) (y + 7) = C a b x y := by
  have hs : succ a b (x + 7) (y + 7) = (succ a b x y).map (sh 7 7) := by
    simp only [succ, mv_shift x (by omega), mv_shift y (by omega), List.map_append, List.map_map]
    rfl
  unfold C
  rw [hs, L_shift a b x y (by omega) (by omega), List.isEmpty_map, List.all_map]
  congr 2
  apply all_congr'
  intro Q hQ
  rcases mem_succ.1 hQ with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  all_goals
    have := mv_bound hu
    simp only [Function.comp, sh, Lq]
  · rw [L_shift _ _ _ _ (by omega) (by omega)]
  · rw [L_shift _ _ _ _ (by omega) (by omega)]
  · rw [L_shift _ _ _ _ (by omega) (by omega)]
  · rw [L_shift _ _ _ _ (by omega) (by omega)]

lemma C_shiftY (a b x y : ℕ) (h : x + 10 ≤ y) : C a b x (y + 7) = C a b x y := by
  have hs : succ a b x (y + 7) = (succ a b x y).map (sh 0 7) := by
    simp only [succ, mv_shift y (by omega), List.map_append, List.map_map]
    rfl
  unfold C
  rw [hs, L_shiftY a b x y (by omega), List.isEmpty_map, List.all_map]
  congr 2
  apply all_congr'
  intro Q hQ
  rcases mem_succ.1 hQ with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  all_goals
    have := mv_bound hu
    simp only [Function.comp, sh, Lq, Nat.add_zero]
  · rw [L_shiftY _ _ _ _ (by omega)]
  · rw [L_shiftY _ _ _ _ (by omega)]
  · rw [L_shiftY _ _ _ _ (by omega)]
  · rw [L_shiftY _ _ _ _ (by omega)]

lemma C_shiftX (a b x y : ℕ) (h : y + 10 ≤ x) : C a b (x + 7) y = C a b x y := by
  have hs : succ a b (x + 7) y = (succ a b x y).map (sh 7 0) := by
    simp only [succ, mv_shift x (by omega), List.map_append, List.map_map]
    rfl
  unfold C
  rw [hs, L_shiftX a b x y (by omega), List.isEmpty_map, List.all_map]
  congr 2
  apply all_congr'
  intro Q hQ
  rcases mem_succ.1 hQ with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  all_goals
    have := mv_bound hu
    simp only [Function.comp, sh, Lq, Nat.add_zero]
  · rw [L_shiftX _ _ _ _ (by omega)]
  · rw [L_shiftX _ _ _ _ (by omega)]
  · rw [L_shiftX _ _ _ _ (by omega)]
  · rw [L_shiftX _ _ _ _ (by omega)]

lemma reduce_ind (P : ℕ → ℕ → Prop) (M D : ℕ)
    (h1 : ∀ x y, M ≤ x → M ≤ y → P x y → P (x + 7) (y + 7))
    (h2 : ∀ x y, x + D ≤ y → P x y → P x (y + 7))
    (h3 : ∀ x y, y + D ≤ x → P x y → P (x + 7) y)
    (hb : ∀ x y, x < M + D + 14 → y < M + D + 14 → P x y) : ∀ x y, P x y := by
  intro x y
  induction h : x + y using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    by_cases c1 : M + 7 ≤ x ∧ M + 7 ≤ y
    · have := h1 (x - 7) (y - 7) (by omega) (by omega) (ih _ (by omega) (x - 7) (y - 7) rfl)
      rwa [show x - 7 + 7 = x by omega, show y - 7 + 7 = y by omega] at this
    by_cases c2 : x + D + 7 ≤ y
    · have := h2 x (y - 7) (by omega) (ih _ (by omega) x (y - 7) rfl)
      rwa [show y - 7 + 7 = y by omega] at this
    by_cases c3 : y + D + 7 ≤ x
    · have := h3 (x - 7) y (by omega) (ih _ (by omega) (x - 7) y rfl)
      rwa [show x - 7 + 7 = x by omega] at this
    exact hb x y (by omega) (by omega)

def boxC : Bool :=
  (List.range 2).all fun a => (List.range 3).all fun b =>
    (List.range 47).all fun x => (List.range 47).all fun y => C a b x y

set_option maxHeartbeats 0 in
lemma boxC_eq : boxC = true := by decide +kernel

lemma C_all : ∀ x y, ∀ a < 2, ∀ b < 3, C a b x y = true := by
  apply reduce_ind (fun x y => ∀ a < 2, ∀ b < 3, C a b x y = true) 23 10
  · intro x y hx hy h a ha b hb; rw [C_shift a b x y hx hy]; exact h a ha b hb
  · intro x y hxy h a ha b hb; rw [C_shiftY a b x y hxy]; exact h a ha b hb
  · intro x y hxy h a ha b hb; rw [C_shiftX a b x y hxy]; exact h a ha b hb
  · intro x y hx hy a ha b hb
    have := boxC_eq
    simp only [boxC, List.all_eq_true, List.mem_range] at this
    exact this a ha b hb x hx y hy


lemma main_ind (n : ℕ) : ∀ a b x y, a ≤ 1 → b ≤ 2 → a + b + x + y ≤ n →
    (winsUpTo n [a, b, x, y] ↔ L a b x y = false) := by
  induction n with
  | zero =>
    intro a b x y ha hb hs
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ x = 0 ∧ y = 0 := by omega
    simp only [winsUpTo, true_iff]
    decide
  | succ n ih =>
    intro a b x y ha hb hs
    have hC := C_all x y a (by omega) b (by omega)
    have key : ∀ Q ∈ succ a b x y, (winsUpTo n Q ↔ Lq Q = false) := by
      intro Q hQ
      rcases mem_succ.1 hQ with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      all_goals
        have := mv_bound hu
        simp only [Lq]
        exact ih _ _ _ _ (by omega) (by omega) (by omega)
    unfold C at hC
    rw [beq_iff_eq] at hC
    simp only [winsUpTo, step_iff]
    rw [hC]
    constructor
    · rintro (h | ⟨Q, hQ, hw⟩)
      · have : succ a b x y = [] := List.eq_nil_iff_forall_not_mem.2 (fun Q hQ => h ⟨Q, hQ⟩)
        simp [this]
      · rw [key Q hQ] at hw
        have : (succ a b x y).all (fun Q => !Lq Q) = false := by
          rw [Bool.eq_false_iff]
          intro hall
          rw [List.all_eq_true] at hall
          have := hall Q hQ
          simp_all
        simp [this]
    · intro h
      by_cases he : succ a b x y = []
      · left; rintro ⟨Q, hQ⟩; simp [he] at hQ
      · right
        have hne : (succ a b x y).isEmpty = false := by
          cases hs : succ a b x y with
          | nil => exact absurd hs he
          | cons _ _ => rfl
        rw [hne] at h
        simp only [Bool.not_false, Bool.true_and, List.all_eq_false] at h
        obtain ⟨Q, hQ, hQ'⟩ := h
        refine ⟨Q, hQ, ?_⟩
        rw [key Q hQ]
        simpa using hQ'

def LPb (m d : ℕ) : Bool :=
  match d % 7 with
  | 0 => m % 7 == 1
  | 1 => m % 7 == 5
  | 2 => m % 7 == 0 || m % 7 == 1
  | 3 => m % 7 == 3 || m % 7 == 4
  | 5 => m % 7 == 2 || m % 7 == 3 || m % 7 == 6
  | _ => false

lemma LPb_iff (m d : ℕ) : LPb m d = true ↔ LosesPair m d := by
  unfold LPb LosesPair
  split <;> simp_all [or_assoc]

lemma LPb_m7 (m d : ℕ) : LPb (m + 7) d = LPb m d := by
  simp [LPb, Nat.add_mod_right]

lemma LPb_d7 (m d : ℕ) : LPb m (d + 7) = LPb m d := by
  simp [LPb, Nat.add_mod_right]

def Rb (x y : ℕ) : Bool := decide (0 < max x y - min x y) && LPb (min x y) (max x y - min x y)

def boxR : Bool :=
  (List.range 39).all fun x => (List.range 39).all fun y =>
    !(decide (13 ≤ min x y)) || (L 1 2 x y == Rb x y)

set_option maxHeartbeats 0 in
lemma boxR_eq : boxR = true := by decide +kernel

lemma final_eq : ∀ x y, 13 ≤ min x y → L 1 2 x y = Rb x y := by
  apply reduce_ind (fun x y => 13 ≤ min x y → L 1 2 x y = Rb x y) 19 6
  · intro x y hx hy _ _
    rw [L_shift 1 2 x y hx hy]
    unfold Rb
    rw [show min (x + 7) (y + 7) = min x y + 7 by omega,
      show max (x + 7) (y + 7) - (min x y + 7) = max x y - min x y by omega, LPb_m7]
    exact ‹13 ≤ min x y → _› (by omega)
  · intro x y hxy h hm
    rw [L_shiftY 1 2 x y (by omega), h (by omega)]
    unfold Rb
    rw [show min x (y + 7) = x by omega, show max x (y + 7) - x = (y - x) + 7 by omega, LPb_d7,
      show min x y = x by omega, show max x y - x = y - x by omega]
    rw [decide_eq_true (show 0 < y - x by omega), decide_eq_true (show 0 < y - x + 7 by omega)]
  · intro x y hxy h hm
    rw [L_shiftX 1 2 x y (by omega), h (by omega)]
    unfold Rb
    rw [show min (x + 7) y = y by omega, show max (x + 7) y - y = (x - y) + 7 by omega, LPb_d7,
      show min x y = y by omega, show max x y - y = x - y by omega]
    rw [decide_eq_true (show 0 < x - y by omega), decide_eq_true (show 0 < x - y + 7 by omega)]
  · intro x y hx hy hm
    have := boxR_eq
    simp only [boxR, List.all_eq_true, List.mem_range] at this
    have h := this x hx y hy
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h
    rcases h with h | h
    · exact absurd hm h
    · exact h

end M124H

open M124H in
theorem solution (x y : ℕ) (hm : 13 ≤ min x y) :
    ¬ winning [1,2,x,y] ↔
      0 < max x y-min x y ∧ LosesPair (min x y) (max x y-min x y) := by
  have hw : winning [1, 2, x, y] ↔ L 1 2 x y = false :=
    main_ind _ 1 2 x y (by omega) (by omega) (by simp; omega)
  rw [hw, final_eq x y hm]
  unfold Rb
  simp [LPb_iff]
