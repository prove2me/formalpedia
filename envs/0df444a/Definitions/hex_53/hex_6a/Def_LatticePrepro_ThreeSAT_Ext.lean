-- Prove2me | Definitions.hex_53.hex_6a.Def_LatticePrepro_ThreeSAT_Ext
-- name    : LatticePrepro_ThreeSAT_Ext
-- status  : Definition
-- author  : @WizardOfMenlo
-- created : 2026-11-20T00:12:25.340791+00:00
-- url     : https://prove2.me/theorems/536a42af-c1a9-4191-b640-4c7e93217cf4
-- title:
--   The quadratic verifier for 3SAT (proof of Theorem 5.1)
-- statement:
--   **The 3SAT verifier** (`ThreeSAT.verifier p v`). For a prime $p$ and a number $v$ of variables, this is the quadratic verifier over $\mathbb F_p$ obtained from the 3SAT verifier circuit `ThreeSAT.circuit v` by reading the circuit as a gate verifier (Definitions 3.13–3.14) and replacing its gates by quadratic gate equations (Claim 3.15).
--
--   Its instances are the bit strings of length $n=(2v)^{3}$, one bit for each possible clause, and its language is the set of encodings of satisfiable 3SAT instances on $v$ variables.
--
--   This is the verifier $V_n$ in the proof of Theorem 5.1.
-- source:
--   G. Fenzi, G. Weissenberg, Nearly Optimal Hardness for CVP and NCP with Preprocessing (STOC 2027 submission #847; IACR ePrint 2026/2634, https://eprint.iacr.org/2026/2634), proof of Theorem 5.1 (\label{thm:approximation-hardness}), with Definitions 3.13–3.14 (\label{def:verifier}, \label{def:computation-assignment}) and Claim 3.15 (\label{clm:verifier-system}); Lean: LatticePrepro/ThreeSAT.lean, LatticePrepro.ThreeSAT.verifier

import Mathlib
import Definitions.hex_9b.hex_05.Def_LatticePrepro_Basic_Blocks
import Definitions.hex_30.hex_99.Def_LatticePrepro_Reduction_LinearSystem
import Definitions.hex_9f.hex_be.Def_LatticePrepro_Conversions_Codes
import Definitions.hex_44.hex_93.Def_LatticePrepro_Conversions_Codes_Ext
import Definitions.hex_42.hex_39.Def_LatticePrepro_Conversions_ConstructionA
import Definitions.hex_de.hex_23.Def_LatticePrepro_Conversions_ConstructionA_Ext
import Definitions.hex_4d.hex_be.Def_LatticePrepro_Conversions_Hadamard
import Definitions.hex_e4.hex_ee.Def_LatticePrepro_Conversions_Hadamard_Ext
import Definitions.hex_4a.hex_8a.Def_LatticePrepro_Conversions_Padding
import Definitions.hex_d3.hex_b6.Def_LatticePrepro_Conversions_Lattices
import Definitions.hex_b5.hex_65.Def_LatticePrepro_Conversions_Lattices_Ext
import Definitions.hex_94.hex_48.Def_LatticePrepro_Lattices_Distance
import Definitions.hex_a3.hex_33.Def_LatticePrepro_Moments_Basic
import Definitions.hex_7e.hex_88.Def_LatticePrepro_Moments_Representation
import Definitions.hex_d3.hex_36.Def_LatticePrepro_Verifier_Quadratic
import Definitions.hex_ae.hex_f5.Def_LatticePrepro_Reduction_FixedSystem
import Definitions.hex_cc.hex_05.Def_LatticePrepro_Tables_Digits
import Definitions.hex_7c.hex_01.Def_LatticePrepro_Tables_FieldSetup
import Definitions.hex_9e.hex_26.Def_LatticePrepro_Tables_Hankel
import Definitions.hex_a5.hex_e4.Def_LatticePrepro_Tables_Construction
import Definitions.hex_79.hex_a9.Def_LatticePrepro_Tables_ElementTable
import Definitions.hex_1a.hex_fa.Def_LatticePrepro_Tables_TableSoundness
import Definitions.hex_84.hex_c8.Def_LatticePrepro_Tables_Explicit
import Definitions.hex_06.hex_f3.Def_LatticePrepro_Lattices_Mathlib
import Definitions.hex_70.hex_a6.Def_LatticePrepro_Main
import Definitions.hex_ce.hex_11.Def_LatticePrepro_Verifier_Gates
import Definitions.hex_9e.hex_6b.Def_LatticePrepro_Verifier_Circuit
import Definitions.hex_08.hex_ac.Def_LatticePrepro_Verifier_Expr
import Definitions.hex_d4.hex_07.Def_LatticePrepro_Verifier_ThreeSAT
import Definitions.hex_db.hex_e4.Def_LatticePrepro_ThreeSAT

/-! Further definitions from `LatticePrepro/ThreeSAT.lean`, continuing `Def_LatticePrepro_ThreeSAT`. -/

namespace LatticePrepro

namespace ThreeSAT

/-- The quadratic verifier of the 3SAT verifier circuit over `𝔽_p`. -/
abbrev verifier (p v : ℕ) : QuadraticVerifier p := (circuit v).toGateVerifier.toQuadratic p

end ThreeSAT

end LatticePrepro


