-- Prove2me | solution 1 for Montgomery.Dense.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:31:58.20404+00:00
-- url     : https://prove2.me/submissions/af8f42dd-b8fc-4426-a5d4-ebca0c0033b5

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
namespace Dense
theorem _root_.solution {n : ℕ} {δ δ' : ℝ} (hD : Dense G part n δ) (h : δ ≤ δ') :
    Dense G part n δ' where
  partite := hD.partite
  card_part := hD.card_part
  deg v j hj := le_trans (by gcongr) (hD.deg v j hj)
  δ_nonneg := hD.δ_nonneg.trans h
end Dense
end Montgomery
