-- Prove2me | solution 1 for TwoMasterRoommates.Capped.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:39:39.838282+00:00
-- url     : https://prove2.me/submissions/65ed4a01-3da6-46bb-8267-e47e1a5f5193

import Definitions.hex_bb.hex_cc.Def_WSR_Base
import Definitions.hex_e8.hex_53.Def_WSR_PMA
import Definitions.hex_62.hex_a9.Def_WSR_PDE
import Definitions.hex_b0.hex_07.Def_WSR_PGL2
import Definitions.hex_18.hex_46.Def_WSR_PPU
import Definitions.hex_40.hex_69.Def_WSR_PKB
import Definitions.hex_7e.hex_74.Def_WSR_PKO
import Definitions.hex_b8.hex_31.Def_WSR_PPRE2
import Definitions.hex_ec.hex_48.Def_WSR_PKMf
import Definitions.hex_84.hex_8c.Def_WSR_PKMe
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open Light TwoMasterRoommates.Capped
def allProg : List (ℕ × Stmt) :=
  progMain ++ progDecide ++ progDense ++ GL.progGlob ++ progPush ++ KBw.progChk ++ KBw.progKbuild ++ progPre ++
    progKopt ++ progKmand
def PW : Program := buildP allProg 70
theorem allProg_nodup : (allProg.map Prod.fst).Nodup := by
  simp only [allProg, progMain, progDecide, progDense, GL.progGlob, progPush, KBw.progChk,
    KBw.progKbuild, progPre, progKopt, progKmand, KMP.progKmand, List.map_append, List.map_cons,
    List.map_nil, iGlob, GL.iDivp, iPush]
  decide
theorem allProg_lt_aux : ∀ i ∈ allProg.map Prod.fst, i < 70 := by
  simp only [allProg, progMain, progDecide, progDense, GL.progGlob, progPush, KBw.progChk,
    KBw.progKbuild, progPre, progKopt, progKmand, KMP.progKmand, List.map_append, List.map_cons,
    List.map_nil, iGlob, GL.iDivp, iPush]
  decide
theorem allProg_lt : ∀ p ∈ allProg, p.1 < 70 :=
  fun p hp => allProg_lt_aux p.1 (List.mem_map_of_mem hp)
theorem allProg_get {L : List (ℕ × Stmt)} (hsub : ∀ p ∈ L, p ∈ allProg) :
    ∀ p ∈ L, PW[p.1]? = some p.2 :=
  buildP_sub allProg_nodup allProg_lt hsub
theorem specMain_PW (hPre : SpecPre PW) (hKm : SpecKmand PW) : SpecMain PW := by
  have hKo := specKopt_ok PW (allProg_get (fun p hp => by simp [allProg, hp])) hKm
  have hKb := KBw.specKbuild_ok PW (allProg_get (fun p hp => by simp [allProg, hp]))
  have hC := KBw.specChk_ok PW (allProg_get (fun p hp => by simp [allProg, hp])) hPre hKb hKo
  have hPu := specPush_ok PW (allProg_get (fun p hp => by simp [allProg, hp])) hC
  have hG := GL.specGlob_ok PW (allProg_get (fun p hp => by simp [allProg, hp])) hPu
  have hD := specDense_ok PW (allProg_get (fun p hp => by simp [allProg, hp]))
  have hDe := specDecide_ok PW (allProg_get (fun p hp => by simp [allProg, hp])) hD hG
  exact specMain_ok PW (allProg_get (fun p hp => by simp [allProg, hp])) hDe
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
open TwoMasterRoommates.Capped in
theorem solution :
    ∃ P : Light.Program, ∃ D C d c : ℕ, 0 < C ∧
      ∀ (n : ℕ) {R : Type} [LinearOrder R] (I : Instance R n)
        (J : Instance ℤ n), SameComparisons I J →
      ∃ S : ℕ, S ≤ C * (n + 1)^d ∧
        Light.Ends ⟨((n + 2)^c : ℤ), S, D⟩ P 0 entry (start J)
          (C * (n + 1)^31) (Reports I S) :=
  WSR.top_of_main WSR.PW
    (WSR.specMain_PW (WSR.specPre_ok WSR.PW (WSR.allProg_get (fun p hp => by simp [WSR.allProg, hp])))
      (WSR.specKmand_ok WSR.PW (WSR.allProg_get (fun p hp => by simp [WSR.allProg, hp]))))
