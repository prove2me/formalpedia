-- Prove2me | Definitions.hex_95.hex_31.Def_ComparatorChallenges_Paper1Solution
-- name    : ComparatorChallenges_Paper1Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T03:52:39.904105+00:00
-- url     : https://prove2.me/theorems/9531cc97-0aee-5d9b-86cc-33fcc68429e5
-- title:
--   Paper1 Solution
-- statement:
--   Definitions and structural lemmas for Paper1 Solution, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/ComparatorChallenges/Paper1Solution.lean

import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Definitions.hex_50.hex_45.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneLimit
import Definitions.hex_36.hex_00.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportLimit
import Definitions.hex_10.hex_98.Def_Quantum_QuantumEntropy_SandwichedRenyi_TripartiteSSA
import Definitions.hex_70.hex_45.Def_Quantum_TraceInequality_JensenOperatorInequalityInterval
import Definitions.hex_7d.hex_8b.Def_Quantum_TraceInequality_LownerHeinz_GlobalDegeneracy
import Definitions.hex_47.hex_86.Def_Quantum_TraceInequality_JensenOperatorInequalityFinite
import Definitions.hex_2f.hex_7f.Def_Quantum_QuantumEntropy_SandwichedRenyi_Theorem1
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Definitions.hex_3f.hex_98.Def_Quantum_TraceInequality_LownerHeinz_RpowZeroOne
import Definitions.hex_8e.hex_6b.Def_Quantum_TraceInequality_LownerHeinz_RpowOneTwo
import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
import Definitions.hex_96.hex_17.Def_Quantum_TraceInequality_JensenOperatorInequality
import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
set_option autoImplicit true
namespace ComparatorChallenges.Paper1
open QuantumState
open TensorProduct
open scoped ComplexOrder MatrixOrder Topology
universe u v w
attribute [local instance 2000] NormedAlgebra.toAlgebra
section
attribute [local instance 2000]
  NormedSpace.toModule NormedSpace.complexToReal NonUnitalCStarAlgebra.toNormedSpace
end
section
open QuantumChannel VonNeumann
end
section
open QuantumChannel SandwichedRenyiRelativeEntropy
end
section
open QuantumChannel SandwichedRenyiRelativeEntropy
end
section
open QuantumChannel SandwichedRenyiRelativeEntropy
end
section
open QuantumChannel SandwichedRenyiRelativeEntropy
end
section
open QuantumChannel LownerHeinzCore
end
section
open QuantumChannel LownerHeinzCore
end
section
open QuantumChannel LownerHeinzTheorem
end
section
open QuantumChannel LownerHeinzTheorem
end
section
open QuantumChannel LownerHeinzTheorem
end
section
open QuantumChannel JensenOperatorInequality LownerHeinzTheorem
end
section
open QuantumChannel SandwichedRenyiRelativeEntropy
end
section
open QuantumChannel SandwichedRenyiRelativeEntropy
end
section
open QuantumChannel JensenOperatorInequality LownerHeinzTheorem
end
section
open QuantumChannel JensenOperatorInequality LownerHeinzTheorem
end
end ComparatorChallenges.Paper1


