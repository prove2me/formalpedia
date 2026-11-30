-- Prove2me | Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:08:06.228344+00:00
-- url     : https://prove2.me/theorems/39eee415-9051-4266-bd2f-28eb277c34e2
-- title:
--   Export Families
-- statement:
--   Definitions and structural lemmas for Export Families, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StatementFamilies/ExportFamilies.lean

import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions
def FamilyThinScalesBound {eps : ℝ} (Fm : FamP eps) (C : ℝ) : Prop := ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, aux₃ (Fm.L x i) C
def OrbitValuationBound {eps : ℝ} (Fm : FamP eps) : Prop := ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, aux₃ (Fm.L x i) C
def AdmFC {eps : ℝ} (Fm : FamP eps) (C : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), admitted (Fm.L x i) (Fm.params x hx i) C
def AdmF {eps : ℝ} (Fm : FamP eps) : Prop := ∃ C : ℝ, AdmFC Fm C
def KudlaFamilyStatement {eps : ℝ} (Fm : FamP eps) : Prop := AdmF Fm → OrbitValuationBound Fm
def UniformExportStatement (eps : ℝ) : Prop := ∀ Ca : ℝ, ∃ C : ℝ, ∀ Fm : FamP eps, AdmFC Fm Ca → FamilyThinScalesBound Fm C
end Formalism.MainNotions.TwistedPlaces
namespace Formalism.MainNotions.ExportFamilies
open Formalism.BasicNotions Formalism.MainNotions
abbrev FamilyThinScalesBound {eps : ℝ} (Fm : FamP eps) (C : ℝ) : Prop := TwistedPlaces.FamilyThinScalesBound Fm C
abbrev OrbitValuationBound {eps : ℝ} (Fm : FamP eps) : Prop := TwistedPlaces.OrbitValuationBound Fm
abbrev AdmFC {eps : ℝ} (Fm : FamP eps) (C : ℝ) : Prop := TwistedPlaces.AdmFC Fm C
abbrev AdmF {eps : ℝ} (Fm : FamP eps) : Prop := TwistedPlaces.AdmF Fm
abbrev KudlaFamilyStatement {eps : ℝ} (Fm : FamP eps) : Prop := TwistedPlaces.KudlaFamilyStatement Fm
abbrev UniformExportStatement (eps : ℝ) : Prop := TwistedPlaces.UniformExportStatement eps
end Formalism.MainNotions.ExportFamilies
end


