-- Prove2me | solution 1 for PeterfalviProblem.legWeight_true
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:36:10.565663+00:00
-- url     : https://prove2.me/submissions/e0d5efe1-62bf-4f38-8aaf-686ef8b62f7a

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (Kp Kr : GaloisField p q) : legWeight Kp Kr true = Kp := rfl
end PeterfalviProblem
