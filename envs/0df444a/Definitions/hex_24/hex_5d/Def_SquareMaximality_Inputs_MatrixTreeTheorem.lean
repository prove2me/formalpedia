-- Prove2me | Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
-- name    : SquareMaximality_Inputs_MatrixTreeTheorem
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T13:13:22.81216+00:00
-- url     : https://prove2.me/theorems/245d4aa7-8419-51d5-bc07-ebd83bfba95e
-- title:
--   Matrix Tree Theorem
-- statement:
--   Definitions and structural lemmas for Matrix Tree Theorem, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeTheorem.lean

import Definitions.hex_7f.hex_6c.Def_SquareMaximality_Inputs_MatrixTreeProof
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
open scoped BigOperators Matrix
namespace Multigraph
namespace LabeledMultigraph
noncomputable section
universe uV uE
variable {V : Type uV} {E : Type uE} [DecidableEq V]
    (G : LabeledMultigraph V E)
noncomputable local instance matrixTreeTheoremDecidableEqE : DecidableEq E :=
  Classical.decEq E
noncomputable local instance (priority := 100) matrixTreeTheoremDecidable
    (p : Prop) : Decidable p :=
  Classical.propDecidable p
end
end LabeledMultigraph
end Multigraph
universe uV uE
end SquareMaximality


