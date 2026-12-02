-- Prove2me | Definitions.hex_2e.hex_7d.Def_Quantum_QuantumEntropy_SandwichedRenyi_SRAdapter
-- name    : Quantum_QuantumEntropy_SandwichedRenyi_SRAdapter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:49:58.509631+00:00
-- url     : https://prove2.me/theorems/2e7d315a-e584-577c-b83b-263c4d99e0df
-- title:
--   SRAdapter
-- statement:
--   Definitions and structural lemmas for SRAdapter, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/SRAdapter.lean

import Definitions.hex_1f.hex_87.Def_Quantum_QuantumEntropy_UmegakiDPI_Interface
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Theorems.hex_22.hex_e9.Thm_SandwichedRenyiRelativeEntropy_umegakiNorm_monotone_pd

set_option autoImplicit true
theorem UmegakiDPI.monotoneOnPosDef_via_sandwichedRenyi : UmegakiDPI.MonotoneOnPosDef :=
  SandwichedRenyiRelativeEntropy.umegakiNorm_monotone_pd
def UmegakiDPI.sandwichedRenyiProvider : UmegakiDPI.Provider where
  route := .sandwichedRenyi
  monotoneOnPosDef := UmegakiDPI.monotoneOnPosDef_via_sandwichedRenyi


