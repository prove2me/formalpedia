-- Prove2me | solution 1 for collatz_all_29_deep_ternary_cylinders_have_smaller_target_6014
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T20:06:45.671884+00:00
-- url     : https://prove2.me/submissions/e8433aa4-871d-4c7f-aad4-c11a94c52aa0

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

private def trace (steps slope offset : ℕ) : Option (ℕ×ℕ) :=
  match steps with
  | 0 => some (slope,offset)
  | steps+1 =>
    if slope%2 ≠ 0 then none
    else if offset%2 = 0 then trace steps (slope/2) (offset/2)
    else trace steps (3*slope) (3*offset+1)

private theorem trace_sound (steps slope offset a b q : ℕ)
    (he : trace steps slope offset = some (a,b)) :
    collatzStep^[steps] (slope*q+offset) = a*q+b := by
  induction steps generalizing slope offset with
  | zero =>
    have hs : slope=a ∧ offset=b := by simpa [trace] using he
    simp [hs.1,hs.2]
  | succ steps ih =>
    rw [Function.iterate_succ_apply]
    simp only [trace] at he
    by_cases hs : slope%2=0
    · rw [if_neg (by omega : ¬ slope%2≠0)] at he
      have hA : 2*(slope/2)=slope := by omega
      have hprod : slope*q=2*((slope/2)*q) := by rw [←mul_assoc,hA]
      by_cases ho : offset%2=0
      · rw [if_pos ho] at he
        have hB : 2*(offset/2)=offset := by omega
        have htotal : slope*q+offset=2*((slope/2)*q+offset/2) := by
          rw [Nat.mul_add,←mul_assoc,hA,hB]
        have hout : collatzStep (slope*q+offset)=(slope/2)*q+offset/2 := by
          rw [htotal,collatzStep,if_pos (Nat.even_iff.mpr (by omega))]
          omega
        rw [hout]
        exact ih _ _ he
      · rw [if_neg ho] at he
        have hout : collatzStep (slope*q+offset)=(3*slope)*q+(3*offset+1) := by
          rw [collatzStep,if_neg (by rw [Nat.even_iff,hprod]; omega)]
          ring
        rw [hout]
        exact ih _ _ he
    · simp [hs] at he

/-- Each row gives the input cylinder and its affine smaller predecessor. -/
private structure Row where
  depth : ℕ
  residue : ℕ
  modulus : ℕ
  sourceSlope : ℕ
  sourceSeed : ℕ
  steps : ℕ

private def rows : List Row := [
  ⟨32, 1672061186034281, 1853020188851841, 1803473947459584, 1627353444777437, 62⟩,
  ⟨36, 58704005309031398, 150094635296999121, 115422332637413376, 45143207247347165, 72⟩,
  ⟨36, 97107124886974532, 150094635296999121, 115422332637413376, 74675093136997853, 72⟩,
  ⟨32, 651452410143227, 1853020188851841, 1803473947459584, 634033809653213, 62⟩,
  ⟨34, 5700208588753223, 16677181699666569, 14427791579676672, 4931374075084253, 67⟩,
  ⟨36, 23818728745861679, 150094635296999121, 115422332637413376, 18316532278885853, 72⟩,
  ⟨34, 10748964767363219, 16677181699666569, 14427791579676672, 9299162541587933, 67⟩,
  ⟨31, 463255047212960, 617673396283947, 450868486864896, 338151365148125, 59⟩,
  ⟨34, 9185478983019479, 16677181699666569, 14427791579676672, 7946557080993245, 67⟩,
  ⟨34, 1188900648511391, 16677181699666569, 14427791579676672, 1028543735659997, 67⟩,
  ⟨34, 3354979912237613, 16677181699666569, 14427791579676672, 2902465884192221, 67⟩,
  ⟨34, 8403736090847609, 16677181699666569, 14427791579676672, 7270254350695901, 67⟩,
  ⟨34, 11286413005731383, 16677181699666569, 14427791579676672, 9764120668667357, 67⟩,
  ⟨36, 49689532583674517, 150094635296999121, 115422332637413376, 38211104261799389, 72⟩,
  ⟨32, 1824066748401032, 1853020188851841, 1803473947459584, 1775294667029981, 62⟩,
  ⟨36, 126495771739560785, 150094635296999121, 115422332637413376, 97274876041100765, 72⟩,
  ⟨34, 14804256020504798, 16677181699666569, 14427791579676672, 12807482955005405, 67⟩,
  ⟨36, 53207375598447932, 150094635296999121, 115422332637413376, 40916315182988765, 72⟩,
  ⟨36, 57531390970773593, 150094635296999121, 115422332637413376, 44241470273617373, 72⟩,
  ⟨36, 95934510548716727, 150094635296999121, 115422332637413376, 73773356163268061, 72⟩,
  ⟨36, 22646114407603874, 150094635296999121, 115422332637413376, 17414795305156061, 72⟩,
  ⟨36, 61049233985547008, 150094635296999121, 115422332637413376, 46946681194806749, 72⟩,
  ⟨34, 12459027343989188, 16677181699666569, 14427791579676672, 10778574764113373, 67⟩,
  ⟨36, 99452353563490142, 150094635296999121, 115422332637413376, 76478567084457437, 72⟩,
  ⟨36, 50862146921932322, 150094635296999121, 115422332637413376, 39112841235529181, 72⟩,
  ⟨32, 1349954161019021, 1853020188851841, 1803473947459584, 1313858950004189, 62⟩,
  ⟨36, 127668386077818590, 150094635296999121, 115422332637413376, 98176613014830557, 72⟩,
  ⟨34, 2182365573979808, 16677181699666569, 14427791579676672, 1888011788746205, 67⟩,
  ⟨36, 47857322680146695, 150094635296999121, 115422332637413376, 36802140240346589, 72⟩
]

private def valid (p : Row) : Bool :=
  match trace p.steps p.sourceSlope p.sourceSeed with
  | none => false
  | some (a,b) => decide (a=p.modulus ∧ b=p.residue ∧ p.modulus=3^p.depth ∧
    0<p.sourceSeed ∧ p.sourceSeed<p.residue ∧ p.sourceSlope≤p.modulus ∧
    p.sourceSlope%6561=0 ∧ p.sourceSeed%6561=6014)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem allRowsValid : rows.all valid = true := by
  decide

private theorem checkedRow (n : ℕ) (row : Row) (hrow : row∈rows)
    (hr : n%3^row.depth=row.residue) :
    ∃ k t : ℕ, 0<k ∧ k<n ∧ k%6561=6014 ∧ collatzStep^[t] k=n := by
  have hv := List.all_eq_true.mp allRowsValid row hrow
  cases ht : trace row.steps row.sourceSlope row.sourceSeed with
  | none => simp [valid,ht] at hv
  | some p =>
    obtain ⟨a,b⟩ := p
    have conditions : a=row.modulus ∧ b=row.residue ∧ row.modulus=3^row.depth ∧
        0<row.sourceSeed ∧ row.sourceSeed<row.residue ∧ row.sourceSlope≤row.modulus ∧
        row.sourceSlope%6561=0 ∧ row.sourceSeed%6561=6014 := by
      simpa [valid,ht] using hv
    rcases conditions with ⟨ha,hb,hpow,hp,hl,hs,hm,hmod⟩
    let q := n/row.modulus
    let k := row.sourceSlope*q+row.sourceSeed
    rw [←hpow] at hr
    have hn : n=row.modulus*q+row.residue := by
      have hh := Nat.mod_add_div n row.modulus
      rw [hr] at hh
      simpa [q,Nat.add_comm] using hh.symm
    have hkp : 0<k := Nat.add_pos_right _ hp
    have hklt : k<n := by
      rw [hn]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q hs) hl
    have hkmod : k%6561=6014 := by
      dsimp [k]
      rw [Nat.add_mod,Nat.mul_mod,hm,zero_mul,Nat.zero_mod,zero_add,Nat.mod_mod,hmod]
    refine ⟨k,row.steps,hkp,hklt,hkmod,?_⟩
    have hf := trace_sound row.steps row.sourceSlope row.sourceSeed a b q ht
    rw [ha,hb,←hn] at hf
    exact hf

theorem solution (n : ℕ)
    (h : ∃ depth residue : ℕ, (depth,residue) ∈ ([
      (32, 1672061186034281), (36, 58704005309031398), (36, 97107124886974532),
      (32, 651452410143227), (34, 5700208588753223), (36, 23818728745861679),
      (34, 10748964767363219), (31, 463255047212960), (34, 9185478983019479),
      (34, 1188900648511391), (34, 3354979912237613), (34, 8403736090847609),
      (34, 11286413005731383), (36, 49689532583674517), (32, 1824066748401032),
      (36, 126495771739560785), (34, 14804256020504798), (36, 53207375598447932),
      (36, 57531390970773593), (36, 95934510548716727), (36, 22646114407603874),
      (36, 61049233985547008), (34, 12459027343989188), (36, 99452353563490142),
      (36, 50862146921932322), (32, 1349954161019021), (36, 127668386077818590),
      (34, 2182365573979808), (36, 47857322680146695)
    ] : List (ℕ×ℕ)) ∧ n % 3^depth = residue) :
    ∃ k t : ℕ, 0<k ∧ k<n ∧ k%6561=6014 ∧ collatzStep^[t] k=n := by
  obtain ⟨depth,residue,hkey,hr⟩ := h
  have hrow : (depth,residue) ∈ rows.map (fun r => (r.depth,r.residue)) := hkey
  obtain ⟨row,hmem,he⟩ := List.mem_map.mp hrow
  have hd : row.depth=depth := congrArg Prod.fst he
  have hres : row.residue=residue := congrArg Prod.snd he
  apply checkedRow n row hmem
  rw [hd,hres]
  exact hr
