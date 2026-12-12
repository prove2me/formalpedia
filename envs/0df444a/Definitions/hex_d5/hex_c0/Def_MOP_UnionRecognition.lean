-- Prove2me | Definitions.hex_d5.hex_c0.Def_MOP_UnionRecognition
-- name    : MOP_UnionRecognition
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:34:54.808151+00:00
-- url     : https://prove2.me/theorems/d5c07043-70e5-5c48-bde3-99799fa316f8
-- title:
--   Predicate deciding convex-union realization of a finite intersection relation
-- statement:
--   It takes a natural number $d$ and a binary code $(n,b)$ of a finite set family, and expresses that the set family has a realization agreeing with the nerve of a $d$-dimensional family of open convex sets whose union is also convex.
-- source:
--   R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 , Section 2.4, Definition 2.1 and Proposition 10.1. The finite bit encoding is the formal interface for the decision problem; void and empty complexes follow Section 2.4.

import Definitions.hex_e0.hex_59.Def_MOP_CodeRecognitionInput
import Definitions.hex_2c.hex_ab.Def_MOP_ConvexUnionGap

noncomputable section

namespace MindUploadOpen.UnionRecognition

def UnionInput (d : ℕ) (p : ℕ × ℕ) : Prop :=
  MindUploadOpen.ConvexUnionGap.UnionRepresentable p.1 d
    (MindUploadOpen.CodeRecognition.inputCode p)

end MindUploadOpen.UnionRecognition


