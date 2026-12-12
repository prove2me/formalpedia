-- Prove2me | Definitions.hex_1d.hex_d3.Def_MOP_PolarBitflip
-- name    : MOP_PolarBitflip
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:47:38.788428+00:00
-- url     : https://prove2.me/theorems/1dd3ce00-c035-5941-8708-73d95d62b00c
-- title:
--   Bitflips of activity codes, the polar complex, and weak and strong local obstructions
-- statement:
--   Defines bitflips exchanging firing and non-firing of each cell, the polar complex using positive and negative vertices, its shellability, and contractibility and collapsibility of links of missing faces after every bitflip. Reuses the existing local conditions, finite collapse, shellability, and standard realization.
-- source:
--   Vladimir Itskov, Alex Kunin, and Zvi Rosen, Hyperplane Neural Codes and the Polar Complex, arXiv:1801.02304v3 (4 February 2019), https://arxiv.org/html/1801.02304v3 ; published in Topological Data Analysis, Abel Symposia 15 (2020), pp.343-369, https://vitskov.github.io/homepage/papers/HyperplaneNeuralCodesandthePolarComplexpdf.pdf . Sections 2.2-2.3, Definitions 2.8, 3.1, 3.4 and 4.1. Fin(n+n) uses the first n vertices for active neurons and the final n for inactive neurons. The void-code branch of PolarShellable is explicit; it contributes no missing-face obstruction. Existing MOP23 recursive pure shellability is equivalent to Definition 4.1: a pure codimension-one subcomplex of a simplex boundary is shellable. Existing MOP15 collapsibility uses the same free-face deletion and void endpoint, distinguishing the empty-face-only complex. Existing MOP17 uses missing faces of the downward closure, including the empty face; nonfaces have void links and are harmless.

import Definitions.hex_c8.hex_b0.Def_MOP_LocalMinor
import Definitions.hex_cf.hex_0f.Def_MOP_ShellableBalls
import Mathlib.Topology.Homotopy.Contractible

noncomputable section

namespace MindUploadOpen.PolarBitflip

open MindUploadOpen.ConvexCodes
open MindUploadOpen.LocalMinor
open MindUploadOpen.ShellableBalls

def bitflip {n : ℕ} (C : Code n) (g : Finset (Fin n)) : Code n :=
  {t | ∃ s ∈ C, t = (s \ g) ∪ (g \ s)}

def polarFacet {n : ℕ} (s : Finset (Fin n)) : Finset (Fin (n + n)) :=
  s.image (Fin.castAdd n) ∪ (Finset.univ \ s).image (Fin.natAdd n)

def polarComplex {n : ℕ} (C : Code n) : Code (n + n) :=
  {t | ∃ s ∈ C, t ⊆ polarFacet s}

def PolarShellable {n : ℕ} (C : Code n) : Prop :=
  C = ∅ ∨ Shellable (polarComplex C)

def NoStrongBitflip {n : ℕ} (C : Code n) : Prop :=
  ∀ g : Finset (Fin n), LocallyGreat (bitflip C g)

def NoWeakBitflip {n : ℕ} (C : Code n) : Prop :=
  ∀ g : Finset (Fin n),
    ∀ s ∈ simplicialClosure (bitflip C g), s ∉ bitflip C g →
      ContractibleSpace ↥(realization (faceLink (simplicialClosure (bitflip C g)) s))

end MindUploadOpen.PolarBitflip


