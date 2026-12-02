-- Prove2me | Definitions.hex_7b.hex_5d.Def_Quantum_QuantumEntropy_UmegakiDPI_Provider
-- name    : Quantum_QuantumEntropy_UmegakiDPI_Provider
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:50:53.014505+00:00
-- url     : https://prove2.me/theorems/7b5d6576-41d1-5cc5-a669-c6c49dc9b3da
-- title:
--   Provider
-- statement:
--   Definitions and structural lemmas for Provider, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Provider.lean

import Definitions.hex_14.hex_ab.Def_Quantum_QuantumEntropy_UmegakiDPI_SelectedProvider
set_option autoImplicit true
theorem UmegakiDPI.monotoneOnPosDef : UmegakiDPI.MonotoneOnPosDef :=
  UmegakiDPI.selectedProvider.monotoneOnPosDef
@[deprecated (since := "2026-09-02")]
alias UmegakiDPI.monotone_pd_selected := UmegakiDPI.monotoneOnPosDef


