-- Prove2me | Definitions.hex_be.hex_0c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsIntTens
-- name    : Formalism_LocalToGlobal_InertKernelTheory_DefsIntTens
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:18:07.561315+00:00
-- url     : https://prove2.me/theorems/be0c9324-3349-4114-ad0e-be00a241710e
-- title:
--   Defs Int Tens
-- statement:
--   Definitions and structural lemmas for Defs Int Tens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/DefsIntTens.lean

import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
def blkPt (D : D7) {N N' n n' m m' : ℕ} (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)
    (I : Fin n') (J : Fin n) (z : VC D N N') : VC D m m' :=
  fun τ u v => z τ (eR.symm (I, u)) (eC.symm (J, v))
def blkIdx (D : D7) {N N' n n' m m' : ℕ} (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)
    (I : Fin n') (J : Fin n) (k : D.what₂.Tau × Fin m' × Fin m) : D.what₂.Tau × Fin N' × Fin N :=
  (k.1, eR.symm (I, k.2.1), eC.symm (J, k.2.2))
def TaylorProductOverBlocks : Prop :=
  ∀ (D : D7) (N N' n n' m m' : ℕ) (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)
    (G : Fin n' → Fin n → VC D m m' → ℂ), (∀ I J, AnalyticOnNhd ℂ (G I J) Set.univ) →
    taylorSer D (fun z => ∏ I, ∏ J, G I J (blkPt D eR eC I J z)) =
      ∏ I, ∏ J, MvPowerSeries.rename (blkIdx D eR eC I J) (taylorSer D (G I J))
end Formalism.L2.KerInert


