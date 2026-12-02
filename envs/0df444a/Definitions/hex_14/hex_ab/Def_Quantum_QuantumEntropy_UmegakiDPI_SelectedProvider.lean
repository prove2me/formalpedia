-- Prove2me | Definitions.hex_14.hex_ab.Def_Quantum_QuantumEntropy_UmegakiDPI_SelectedProvider
-- name    : Quantum_QuantumEntropy_UmegakiDPI_SelectedProvider
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:50:26.096149+00:00
-- url     : https://prove2.me/theorems/14ab2f6b-85c6-5f21-82aa-34feb5931dab
-- title:
--   Selected Provider
-- statement:
--   Definitions and structural lemmas for Selected Provider, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/SelectedProvider.lean

import Definitions.hex_2e.hex_7d.Def_Quantum_QuantumEntropy_SandwichedRenyi_SRAdapter
set_option autoImplicit true
namespace UmegakiDPI
def selectedProvider : Provider := sandwichedRenyiProvider
@[deprecated (since := "2026-09-02")]
alias monotone_pd := monotoneOnPosDef_via_sandwichedRenyi
end UmegakiDPI


