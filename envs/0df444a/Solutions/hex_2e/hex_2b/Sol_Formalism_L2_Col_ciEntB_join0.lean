-- Prove2me | solution 1 for Formalism.L2.Col.ciEntB_join0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:20:16.861858+00:00
-- url     : https://prove2.me/submissions/ad67520f-38e0-4c2d-90b5-a8b75230ca9f

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_0e.hex_eb.Thm_Formalism_L2_Col_ciEntB_join

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
namespace Formalism.L2.Col
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] (q : ℕ) (x₀ : HomE E (Examples₂.R0.N 0) (Examples₂.R0.N (0 + 1)))
    (y' : Sp E (Examples₂.R0.N (0 + 1))) {p p' : ℕ} (hp : p < Examples₂.R0.N (0 + 1)) (hp' : p' ≤ Examples₂.R0.N 0) :
    LocE.entB q Examples₂.R0.k (cOf Examples₂.R0 0) (Examples₂.R0.N 0) (cOf Examples₂.R0 (0 + 1)) (Examples₂.R0.N (0 + 1)) (fun i => i + 1) (fun i => i + 1)
      (joinCol (c' := cOf Examples₂.R0 0) (c := cOf Examples₂.R0 (0 + 1)) x₀ y') p p' = if h : p' < Examples₂.R0.N 0 then x₀ (Pi.single ⟨p', h⟩ 1) ⟨p, hp⟩ else (q : E) * y' ⟨p, hp⟩ :=
  ciEntB_join rfl rfl rfl x₀ y' hp hp'
end Formalism.L2.Col
