-- Prove2me | Definitions.hex_dc.hex_ce.Def_Development_WeilBound_CoreStatements_HeckeCharacterDeRham_DeRhamHeckeResults_LAdicHeckeDeRham_LAdicHeckeFields_Reduce
-- name    : Development_WeilBound_CoreStatements_HeckeCharacterDeRham_DeRhamHeckeResults_LAdicHeckeDeRham_LAdicHeckeFields_Reduce
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:37:05.992767+00:00
-- url     : https://prove2.me/theorems/dcce2c35-9c62-57e8-bdb0-2aca40515c32
-- title:
--   Reduce
-- statement:
--   Definitions and structural lemmas for Reduce, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HeckeCharacterDeRham/DeRhamHeckeResults/LAdicHeckeDeRham/LAdicHeckeFields/Reduce.lean

import Mathlib
import Definitions.hex_03.hex_5d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_CoeNeTo6
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_83.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniqueEmbeddingExtension
import Definitions.hex_ec.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLubinTateCharacterUnitaryStatement
import Definitions.hex_47.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGaloisEmbeddingExtensionStatement
import Definitions.hex_f4.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsTer
import Definitions.hex_23.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeRhamRankLubinTateLineStatement
import Definitions.hex_6b.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisCharacterArtinCompatStatement
import Definitions.hex_02.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenUnitSubgroupKerStatement
import Definitions.hex_43.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisOpenSubgroupLocalUnitsStatement
import Definitions.hex_98.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharacterFiniteExtensionStatement
import Definitions.hex_17.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharacterInducedTiedStatement
import Definitions.hex_ba.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharacterInducedTiedSixStatement
import Definitions.hex_2b.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharactersDeRhamJumpZeroStatement
import Definitions.hex_e1.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniqueEmbeddingExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge
open scoped Classical
namespace PositivityTheory.SecR.Hladr
def LTPeriods : Prop := ∀ {l : ℕ} [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied6 l P AI) →
    ∀ (K : FinExt l) (χ : ↥(GK K) →* (↥K.1)ˣ), IsLTChar K χ →
      Continuous (fun g => (((χ g : (↥K.1)ˣ) : ↥K.1) : Om l)) → HasPeriods P K χ
end PositivityTheory.SecR.Hladr
namespace PositivityTheory.SecR.Hladr
end PositivityTheory.SecR.Hladr
namespace PositivityTheory.SecR.Hladr
end PositivityTheory.SecR.Hladr
namespace PositivityTheory.SecR.Hladr
open PositivityTheory.HodgeLocalCharacter.HLC
section Jumps
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime]
  (P : LocPrime l) (AI : LocAinf l P) (hT : Nonempty (LocTied6 l P AI))
  {w : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω} (hA : IsPlaceOver A w)
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O)
  (hI : GlobalTheory.Pst.Induces Bw) (LL' : FinExt l) (hLL : Bw.LL.1 ≤ LL'.1)
include hT hA hI hLL
end Jumps
end PositivityTheory.SecR.Hladr
namespace PositivityTheory.SecR.Hladr
open PositivityTheory.HodgeLocalCharacter.HLC
end PositivityTheory.SecR.Hladr


