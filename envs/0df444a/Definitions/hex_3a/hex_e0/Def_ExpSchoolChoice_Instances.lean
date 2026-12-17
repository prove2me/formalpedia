-- Prove2me | Definitions.hex_3a.hex_e0.Def_ExpSchoolChoice_Instances
-- name    : ExpSchoolChoice_Instances
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:20:10.789713+00:00
-- url     : https://prove2.me/theorems/3ae022e5-2a6a-5123-9450-c4eaa9d15df3
-- title:
--   The Table 2 example and the experimental market (Tables 18–19) with the Appendix A matchings
-- statement:
--   1. **Table 2** (p. 10): four students, four schools, one seat each. Preferences (most preferred first): $i_1: s_2\succ s_3\succ s_1\succ s_4$; $i_2: s_2\succ s_4\succ s_3\succ s_1$; $i_3, i_4: s_4\succ s_3\succ s_2\succ s_1$. Priorities (highest first): $s_1: i_1,i_4,i_3,i_2$; $s_2: i_4,i_3,i_1,i_2$; $s_3: i_2,i_1,i_4,i_3$; $s_4: i_1,i_2,i_4,i_3$. The matchings $\mu^{DA}=(i_1\text{–}s_3,i_2\text{–}s_4,i_3\text{–}s_1,i_4\text{–}s_2)$, $\mu^{EADA}=(i_1\text{–}s_2,i_2\text{–}s_4,i_3\text{–}s_1,i_4\text{–}s_3)$, $\mu^{RM}=(i_1\text{–}s_1,i_2\text{–}s_2,i_3\text{–}s_4,i_4\text{–}s_3)$ (pp. 10–12).
--   2. **The experimental market** (Section 4 and Appendix A): 18 students, 7 schools, capacities $q_{s_1}=q_{s_2}=4$, $q_{s_3}=\dots=q_{s_7}=2$; true preferences of Table 18 and priorities of Table 19 (p. 42–43), transcribed column by column from the rendered pages.
--   3. The Appendix A matchings (p. 43): $\mu^{DA}=(s_1:\{i_1,i_{10},i_{14},i_{15}\}, s_2:\{i_4,i_6,i_{12},i_{18}\}, s_3:\{i_5,i_9\}, s_4:\{i_2,i_{17}\}, s_5:\{i_7,i_{16}\}, s_6:\{i_3,i_{11}\}, s_7:\{i_8,i_{13}\})$, $\mu^{EADA}=(s_1:\{i_1,i_{13},i_{14},i_{15}\}, s_2:\{i_4,i_6,i_{12},i_{18}\}, s_3:\{i_5,i_7\}, s_4:\{i_2,i_9\}, s_5:\{i_{10},i_{16}\}, s_6:\{i_3,i_{11}\}, s_7:\{i_8,i_{17}\})$, $\mu^{RM}=(s_1:\{i_4,i_5,i_9,i_{15}\}, s_2:\{i_7,i_{11},i_{14},i_{18}\}, s_3:\{i_3,i_6\}, s_4:\{i_2,i_{12}\}, s_5:\{i_{13},i_{16}\}, s_6:\{i_1,i_{10}\}, s_7:\{i_8,i_{17}\})$.
--   4. Footnote 10's report for $i_7$ (p. 26): $s_1\succ s_2\succ s_5\succ s_3\succ s_7\succ s_6\succ s_4$.
--
--   **Formalization Note** Students and schools are `Fin n`, `Fin m` with $i_k\mapsto k-1$, $s_k\mapsto k-1$; matchings are maps student $\mapsto$ school.
-- source:
--   Freer, Klein and Ortega, Experimental School Choice with Parents, arXiv:2603.24615v1, Table 2, p. 10; Section 4, p. 13; Appendix A, Tables 18–19, pp. 42–43; footnote 10, p. 26

import Mathlib
import Definitions.hex_db.hex_7f.Def_SchoolChoice_TTC_Model
import Definitions.hex_05.hex_59.Def_ExpSchoolChoice_Model

namespace ExpSchoolChoice

/-!
# The Table 2 example and the experimental market (Tables 18–19, Appendix A)

Freer, Klein and Ortega, *Experimental School Choice with Parents*, arXiv:2603.24615v1:
Table 2, p. 10 (PDF 11); Section 4, p. 13 (PDF 14); Appendix A, Tables 18–19 and the
matchings `μ^DA`, `μ^EADA`, `μ^RM`, pp. 42–43 (PDF 43–44).

**Formalization Note.**
* Students `i_1, …, i_n` are `Fin n` with `i_k ↦ k − 1`; schools `s_1, …, s_m` are `Fin m` with
  `s_k ↦ k − 1`. Every list below is written in these 0-based indices.
* A preference is given as the list of schools from most to least preferred (a column of
  Table 2 or Table 18, read top to bottom), a priority as the list of students from highest to
  lowest priority (a column of Table 2 or Table 19). The tables were transcribed from the
  rendered PDF pages, column by column.
* A matching is the map `student ↦ school`; e.g. `s1:{i1, i10, i14, i15}` in `μ^DA` gives
  `marketMuDA 0 = marketMuDA 9 = marketMuDA 13 = marketMuDA 14 = 0`.
-/

open SchoolChoice.TTC

/-! ## Table 2 (four students, four schools, one seat each) -/

/-- Table 2 preference lists, most preferred first (`i1: s2 ≻ s3 ≻ s1 ≻ s4`, …). -/
def t2PrefList : Fin 4 → Fin 4 → Fin 4 :=
  ![![1, 2, 0, 3],  -- i1: s2 s3 s1 s4
    ![1, 3, 2, 0],  -- i2: s2 s4 s3 s1
    ![3, 2, 1, 0],  -- i3: s4 s3 s2 s1
    ![3, 2, 1, 0]]  -- i4: s4 s3 s2 s1

/-- Table 2 priority lists, highest priority first (`s1: i1 ⊲ i4 ⊲ i3 ⊲ i2`, …). -/
def t2PriList : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 3, 2, 1],  -- s1: i1 i4 i3 i2
    ![3, 2, 0, 1],  -- s2: i4 i3 i1 i2
    ![1, 0, 3, 2],  -- s3: i2 i1 i4 i3
    ![0, 1, 3, 2]]  -- s4: i1 i2 i4 i3

theorem t2PrefList_bijective : ∀ i, Function.Bijective (t2PrefList i) := by decide

theorem t2PriList_bijective : ∀ s, Function.Bijective (t2PriList s) := by decide

/-- Table 2 preferences. -/
def t2Pref : Fin 4 → Pref (Fin 4) := fun i => prefOfList (t2PrefList i) (t2PrefList_bijective i)

/-- Table 2 priorities. -/
def t2Pri : Fin 4 → Priority (Fin 4) :=
  fun s => priorityOfList (t2PriList s) (t2PriList_bijective s)

/-- Table 2 capacities: one seat per school. -/
def t2Cap : Fin 4 → ℕ := fun _ => 1

/-- `μ^DA = (i1–s3, i2–s4, i3–s1, i4–s2)` (p. 10). -/
def t2MuDA : Fin 4 → Fin 4 := ![2, 3, 0, 1]

/-- `μ^EADA = (i1–s2, i2–s4, i3–s1, i4–s3)` (p. 12). -/
def t2MuEADA : Fin 4 → Fin 4 := ![1, 3, 0, 2]

/-- `μ^RM = (i1–s1, i2–s2, i3–s4, i4–s3)` (p. 12). -/
def t2MuRM : Fin 4 → Fin 4 := ![0, 1, 3, 2]

/-! ## The experimental market (18 students, 7 schools) -/

/-- Capacities `q_s1 = q_s2 = 4`, `q_s3 = … = q_s7 = 2` (p. 13, p. 42). -/
def marketCap : Fin 7 → ℕ := ![4, 4, 2, 2, 2, 2, 2]

/-- Table 18 (induced, true preferences), most preferred first, schools 0-based. -/
def marketPrefList : Fin 18 → Fin 7 → Fin 7 :=
  ![
    ![0, 1, 5, 3, 6, 2, 4],  -- i1
    ![1, 3, 6, 0, 4, 2, 5],  -- i2
    ![0, 2, 6, 1, 4, 3, 5],  -- i3
    ![1, 0, 6, 2, 5, 4, 3],  -- i4
    ![0, 1, 2, 5, 4, 3, 6],  -- i5
    ![1, 2, 4, 0, 3, 5, 6],  -- i6
    ![1, 0, 2, 4, 6, 5, 3],  -- i7
    ![1, 6, 2, 4, 0, 5, 3],  -- i8
    ![0, 1, 4, 3, 2, 6, 5],  -- i9
    ![1, 4, 0, 5, 2, 6, 3],  -- i10
    ![1, 6, 2, 0, 3, 4, 5],  -- i11
    ![1, 3, 0, 5, 4, 6, 2],  -- i12
    ![4, 0, 6, 1, 2, 3, 5],  -- i13
    ![1, 4, 0, 3, 6, 2, 5],  -- i14
    ![0, 4, 6, 5, 1, 2, 3],  -- i15
    ![1, 4, 0, 5, 2, 6, 3],  -- i16
    ![6, 3, 0, 4, 1, 2, 5],  -- i17
    ![1, 6, 2, 5, 0, 3, 4]  -- i18
  ]

/-- Table 19 (priorities), highest priority first, students 0-based. -/
def marketPriList : Fin 7 → Fin 18 → Fin 18 :=
  ![
    ![9, 3, 14, 0, 5, 13, 16, 12, 4, 10, 11, 7, 2, 6, 15, 8, 17, 1],  -- s1
    ![0, 5, 11, 14, 17, 3, 8, 7, 12, 13, 9, 15, 4, 6, 2, 16, 10, 1],  -- s2
    ![1, 0, 8, 9, 4, 2, 5, 14, 15, 10, 13, 17, 3, 7, 16, 6, 11, 12],  -- s3
    ![16, 17, 5, 1, 0, 4, 12, 15, 10, 6, 8, 11, 7, 9, 2, 13, 3, 14],  -- s4
    ![15, 6, 11, 9, 4, 12, 13, 5, 16, 1, 14, 8, 3, 0, 2, 7, 17, 10],  -- s5
    ![16, 7, 4, 1, 3, 8, 15, 17, 11, 10, 2, 5, 0, 9, 6, 13, 14, 12],  -- s6
    ![3, 12, 8, 6, 9, 7, 17, 0, 1, 5, 11, 14, 15, 16, 4, 2, 13, 10]  -- s7
  ]

theorem marketPrefList_bijective : ∀ i, Function.Bijective (marketPrefList i) := by decide

theorem marketPriList_bijective : ∀ s, Function.Bijective (marketPriList s) := by decide

/-- The true preferences of the experimental market (Table 18). -/
def marketPref : Fin 18 → Pref (Fin 7) :=
  fun i => prefOfList (marketPrefList i) (marketPrefList_bijective i)

/-- The priorities of the experimental market (Table 19). -/
def marketPri : Fin 7 → Priority (Fin 18) :=
  fun s => priorityOfList (marketPriList s) (marketPriList_bijective s)

/-- `μ^DA = (s1:{i1,i10,i14,i15}, s2:{i4,i6,i12,i18}, s3:{i5,i9}, s4:{i2,i17}, s5:{i7,i16},
s6:{i3,i11}, s7:{i8,i13})` (Appendix A, p. 43), as `student ↦ school`. -/
def marketMuDA : Fin 18 → Fin 7 := ![0, 3, 5, 1, 2, 1, 4, 6, 2, 0, 5, 1, 6, 0, 0, 4, 3, 1]

/-- `μ^EADA = (s1:{i1,i13,i14,i15}, s2:{i4,i6,i12,i18}, s3:{i5,i7}, s4:{i2,i9}, s5:{i10,i16},
s6:{i3,i11}, s7:{i8,i17})` (Appendix A, p. 43). -/
def marketMuEADA : Fin 18 → Fin 7 := ![0, 3, 5, 1, 2, 1, 2, 6, 3, 4, 5, 1, 0, 0, 0, 4, 6, 1]

/-- `μ^RM = (s1:{i4,i5,i9,i15}, s2:{i7,i11,i14,i18}, s3:{i3,i6}, s4:{i2,i12}, s5:{i13,i16},
s6:{i1,i10}, s7:{i8,i17})` (Appendix A, p. 43). -/
def marketMuRM : Fin 18 → Fin 7 := ![5, 3, 2, 0, 0, 2, 1, 6, 0, 5, 1, 3, 4, 1, 0, 4, 6, 1]

/-- Footnote 10's report for subject `i7` (p. 26): `s1 ≻ s2 ≻ s5 ≻ s3 ≻ s7 ≻ s6 ≻ s4`. -/
def footnote10ReportList : Fin 7 → Fin 7 := ![0, 1, 4, 2, 6, 5, 3]

theorem footnote10ReportList_bijective : Function.Bijective footnote10ReportList := by decide

/-- Footnote 10's report for subject `i7`, as a preference. -/
def footnote10Report : Pref (Fin 7) :=
  prefOfList footnote10ReportList footnote10ReportList_bijective

end ExpSchoolChoice


