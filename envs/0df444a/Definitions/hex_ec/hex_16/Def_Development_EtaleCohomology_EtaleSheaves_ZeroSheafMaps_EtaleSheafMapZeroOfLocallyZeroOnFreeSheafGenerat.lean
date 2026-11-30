-- Prove2me | Definitions.hex_ec.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_ZeroSheafMaps_EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerat
-- name    : Development_EtaleCohomology_EtaleSheaves_ZeroSheafMaps_EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:52:28.064542+00:00
-- url     : https://prove2.me/theorems/ec167649-4f92-515c-b7c6-b3336b5edf90
-- title:
--   Etale Sheaf Map Zero Of Locally Zero On Free Sheaf Generat
-- statement:
--   Definitions and structural lemmas for Etale Sheaf Map Zero Of Locally Zero On Free Sheaf Generat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZeroSheafMaps/EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerat.lean

import Definitions.hex_67.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_ZeroSheafMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace LateralTheory.E.LeafShMapZeroPf.Gen
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafShMapZeroPf
abbrev F0 (B : Scheme.{0}) (q : ℕ) : B.Etale ⥤ SShv B q :=
  yoneda ⋙ (Functor.whiskeringRight B.Etaleᵒᵖ (Type 0) (ModuleCat.{1} (ULift.{1} (ZMod q)))).obj
    (uliftFunctor.{1, 0} ⋙ ModuleCat.free (ULift.{1} (ZMod q))) ⋙ presheafToSheaf (EtTop B) _
def e0 (B : Scheme.{0}) (q : ℕ) : OU B q ⋙ DerivedCategory.homologyFunctor (SShv B q) 0 ≅ F0 B q :=
  Functor.isoWhiskerLeft (F0 B q) (DerivedCategory.singleFunctorCompHomologyFunctorIso (SShv B q) 0) ≪≫ Functor.rightUnitor _
def EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerators : Prop := ∀ (B : Scheme.{0}) (q : ℕ) (H H' : SShv B q) (g : H ⟶ H'),
  (∀ (U : B.Etale) (t : (F0 B q).obj U ⟶ H), Cov U (fun U' a => (F0 B q).map a ≫ t ≫ g = 0)) → g = 0
end LateralTheory.E.LeafShMapZeroPf.Gen


