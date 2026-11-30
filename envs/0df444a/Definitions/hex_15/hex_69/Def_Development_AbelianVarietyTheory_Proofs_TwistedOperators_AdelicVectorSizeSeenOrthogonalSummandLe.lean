-- Prove2me | Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicVectorSizeSeenOrthogonalSummandLe
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicVectorSizeSeenOrthogonalSummandLe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:06:07.395332+00:00
-- url     : https://prove2.me/theorems/156977d7-8981-5180-807a-d3d46ead2cd7
-- title:
--   Adelic Vector Size Seen Orthogonal Summand Le
-- statement:
--   Definitions and structural lemmas for Adelic Vector Size Seen Orthogonal Summand Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicVectorSizeSeenOrthogonalSummandLe.lean

import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HtOrth.Transp
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal
variable {D : D7}
def bF {m n : ℕ} (Y : Matrix (Fin m) (Fin n) (AE D)) (v : HeightOneSpectrum (𝓞 D.host.F)) : ℝ≥0 :=
  max 1 (Finset.univ.sup fun p : Fin m × Fin n => absFin D.host.F v (compFin D.host.F D.host.E v (Y p.1 p.2)))
end GlobalTheory.HtOrth.Transp
namespace GlobalTheory.HtOrth.Transp
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal
variable {D : D7}
end GlobalTheory.HtOrth.Transp
namespace GlobalTheory.HtOrth.Transp
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal
variable {D : D7}
open Classical in

def bI {m n : ℕ} (Y : Matrix (Fin m) (Fin n) (AE D)) (w : InfinitePlace D.host.F) : ℝ≥0 :=
  max 1 (Finset.univ.sup fun p : EmbOver D.host.E w × Fin m =>
    ∑ j, ‖infEmb p.1 (compInf D.host.F D.host.E w (Y p.2 j))‖₊)
end GlobalTheory.HtOrth.Transp
namespace GlobalTheory.HtOrth.Transp
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal
variable {D : D7}
end GlobalTheory.HtOrth.Transp
namespace GlobalTheory.HtOrth.Transp
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal
variable {D : D7}
end GlobalTheory.HtOrth.Transp
namespace GlobalTheory.HtOrth.Transp
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal
end GlobalTheory.HtOrth.Transp
end


