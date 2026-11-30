-- Prove2me | Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:18:57.791297+00:00
-- url     : https://prove2.me/theorems/17af1648-add3-5ffe-8775-fb24388037c9
-- title:
--   Support Loc
-- statement:
--   Definitions and structural lemmas for Support Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf
open Matrix NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators
section Fit
variable {R : Type*} [CommRing R]
end Fit
section Pts
variable {K S : Type} [Zero K] [CommRing S]
end Pts
section Scale
variable {K S : Type} [Field K] [CommRing S]
end Scale
section LocLemmas
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end LocLemmas
section Spec
variable {D : Formalism.BasicNotions.D7}
def tw (p : PlF D) (n : ℕ) : (D.s.atP p).Ep :=
  match (D.s.atP p).split with
  | some sg => sg.e.symm (1, (-1) ^ n)
  | none => 1
def cB (δ : ∀ p, (D.s.atP p).Fp) (p : PlF D) : (D.s.atP p).Ep :=
  algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p) * (D.s.atP p).ιE (uP p : D.host.E)
def rho (δ : ∀ p, (D.s.atP p).Fp) (p : PlF D) (x : ℕ) : (D.s.atP p).Ep :=
  Ring.inverse (cB δ p) ^ (D.R.rS - x) * tw p x
def kap (p : PlF D) : (D.s.atP p).Ep := tw p 1 * Ring.inverse (qE p)
end Spec
end Formalism.L2.SG.Pf


