-- Prove2me | Definitions.hex_aa.hex_57.Def_CSL_Generated_FiniteCircuit_FramePathChecks_Nesting_Batch04
-- name    : CSL_Generated_FiniteCircuit_FramePathChecks_Nesting_Batch04
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-24T14:31:09.022797+00:00
-- url     : https://prove2.me/theorems/aa57a31d-61d1-4cc6-9caf-9dd5c047df5e
-- title:
--   Coded sorting library: Generated / FiniteCircuit / FramePathChecks / Nesting / Batch04
-- statement:
--   Module `CodedSorting.Generated.FiniteCircuit.FramePathChecks.Nesting.Batch04` of the Lean development accompanying B. Li, Z. Li, S. Liu, *Undirected Multiple-Unicast Network Coding and Faster External-Memory Integer Sorting*, arXiv:2610.20079, ported to Lean v4.33.1 and Mathlib `0df444a` (namespace `CodedSorting` renamed to `CSL`).
--
--   Generated physical-frame checks. Uncompiled until a build record exists.
--
--   This module is part of the machine-checked proof of Theorem 3.1 (external-memory integer sorting) and is imported by the later modules of that development.
-- source:
--   B. Li, Z. Li, S. Liu, *Undirected Multiple-Unicast Network Coding and Faster External-Memory Integer Sorting*, arXiv:2610.20079 (Theorem 3.1, p.4, and Appendix D); Lean development https://github.com/rtyu-1/coded-sorting-lean, module CodedSorting.Generated.FiniteCircuit.FramePathChecks.Nesting.Batch04

import Definitions.hex_61.hex_94.Def_CSL_Compat
import Definitions.hex_7c.hex_6d.Def_CSL_Generated_FiniteCircuit_FramePathChecks_Entries_Batch00
import Definitions.hex_e7.hex_67.Def_CSL_Generated_FiniteCircuit_FramePathChecks_Entries_Batch02
import Definitions.hex_f9.hex_46.Def_CSL_Generated_FiniteCircuit_FramePathChecks_Entries_Batch03
import Definitions.hex_4f.hex_57.Def_CSL_Generated_FiniteCircuit_FramePathChecks_Entries_Batch04
import Definitions.hex_6b.hex_b4.Def_CSL_Generated_FiniteCircuit_FramePathChecks_TrivialNesting

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_317_391 : canClimb 317 391 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup317, nestingLookup391]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq317 nestingEntries_eq391]
  decide

theorem canClimb_317_412 : canClimb 317 412 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup317, nestingLookup412]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq317 nestingEntries_eq412]
  decide

theorem canClimb_317_422 : canClimb 317 422 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup317, nestingLookup422]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq317 nestingEntries_eq422]
  decide

theorem canClimb_317_459 : canClimb 317 459 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup317, nestingLookup459]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq317 nestingEntries_eq459]
  decide

theorem canClimb_317_483 : canClimb 317 483 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup317, nestingLookup483]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq317 nestingEntries_eq483]
  decide

theorem canClimb_318_378 : canClimb 318 378 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup318, nestingLookup378]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq318 nestingEntries_eq378]
  decide

theorem canClimb_318_380 : canClimb 318 380 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup318, nestingLookup380]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq318 nestingEntries_eq380]
  decide

theorem canClimb_318_411 : canClimb 318 411 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup318, nestingLookup411]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq318 nestingEntries_eq411]
  decide

theorem canClimb_318_421 : canClimb 318 421 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup318, nestingLookup421]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq318 nestingEntries_eq421]
  decide

theorem canClimb_318_444 : canClimb 318 444 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup318, nestingLookup444]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq318 nestingEntries_eq444]
  decide

theorem canClimb_318_504 : canClimb 318 504 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup318, nestingLookup504]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq318 nestingEntries_eq504]
  decide

theorem canClimb_319_379 : canClimb 319 379 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup319, nestingLookup379]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq319 nestingEntries_eq379]
  decide

theorem canClimb_319_410 : canClimb 319 410 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup319, nestingLookup410]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq319 nestingEntries_eq410]
  decide

theorem canClimb_319_447 : canClimb 319 447 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup319, nestingLookup447]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq319 nestingEntries_eq447]
  decide

theorem canClimb_319_465 : canClimb 319 465 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup319, nestingLookup465]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq319 nestingEntries_eq465]
  decide

theorem canClimb_319_477 : canClimb 319 477 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup319, nestingLookup477]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq319 nestingEntries_eq477]
  decide

theorem canClimb_319_495 : canClimb 319 495 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup319, nestingLookup495]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq319 nestingEntries_eq495]
  decide

theorem canClimb_320_382 : canClimb 320 382 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup320, nestingLookup382]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq320 nestingEntries_eq382]
  decide

theorem canClimb_320_418 : canClimb 320 418 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup320, nestingLookup418]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq320 nestingEntries_eq418]
  decide

theorem canClimb_320_435 : canClimb 320 435 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup320, nestingLookup435]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq320 nestingEntries_eq435]
  decide

theorem canClimb_320_464 : canClimb 320 464 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup320, nestingLookup464]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq320 nestingEntries_eq464]
  decide

theorem canClimb_320_481 : canClimb 320 481 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup320, nestingLookup481]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq320 nestingEntries_eq481]
  decide

theorem canClimb_320_492 : canClimb 320 492 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup320, nestingLookup492]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq320 nestingEntries_eq492]
  decide

theorem canClimb_321_383 : canClimb 321 383 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup321, nestingLookup383]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq321 nestingEntries_eq383]
  decide

end CSL.Construction.PhysicalFramePaths

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_321_419 : canClimb 321 419 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup321, nestingLookup419]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq321 nestingEntries_eq419]
  decide

theorem canClimb_321_438 : canClimb 321 438 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup321, nestingLookup438]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq321 nestingEntries_eq438]
  decide

theorem canClimb_321_469 : canClimb 321 469 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup321, nestingLookup469]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq321 nestingEntries_eq469]
  decide

theorem canClimb_321_476 : canClimb 321 476 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup321, nestingLookup476]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq321 nestingEntries_eq476]
  decide

theorem canClimb_321_489 : canClimb 321 489 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup321, nestingLookup489]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq321 nestingEntries_eq489]
  decide

theorem canClimb_322_387 : canClimb 322 387 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup322, nestingLookup387]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq322 nestingEntries_eq387]
  decide

theorem canClimb_322_423 : canClimb 322 423 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup322, nestingLookup423]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq322 nestingEntries_eq423]
  decide

theorem canClimb_322_451 : canClimb 322 451 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup322, nestingLookup451]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq322 nestingEntries_eq451]
  decide

theorem canClimb_322_453 : canClimb 322 453 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup322, nestingLookup453]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq322 nestingEntries_eq453]
  decide

theorem canClimb_322_474 : canClimb 322 474 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup322, nestingLookup474]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq322 nestingEntries_eq474]
  decide

theorem canClimb_322_494 : canClimb 322 494 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup322, nestingLookup494]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq322 nestingEntries_eq494]
  decide

theorem canClimb_323_390 : canClimb 323 390 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup323, nestingLookup390]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq323 nestingEntries_eq390]
  decide

theorem canClimb_323_426 : canClimb 323 426 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup323, nestingLookup426]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq323 nestingEntries_eq426]
  decide

theorem canClimb_323_446 : canClimb 323 446 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup323, nestingLookup446]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq323 nestingEntries_eq446]
  decide

theorem canClimb_323_456 : canClimb 323 456 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup323, nestingLookup456]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq323 nestingEntries_eq456]
  decide

theorem canClimb_323_471 : canClimb 323 471 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup323, nestingLookup471]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq323 nestingEntries_eq471]
  decide

theorem canClimb_323_499 : canClimb 323 499 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup323, nestingLookup499]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq323 nestingEntries_eq499]
  decide

theorem canClimb_324_392 : canClimb 324 392 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup324, nestingLookup392]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq324 nestingEntries_eq392]
  decide

theorem canClimb_324_433 : canClimb 324 433 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup324, nestingLookup433]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq324 nestingEntries_eq433]
  decide

theorem canClimb_324_442 : canClimb 324 442 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup324, nestingLookup442]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq324 nestingEntries_eq442]
  decide

theorem canClimb_324_460 : canClimb 324 460 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup324, nestingLookup460]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq324 nestingEntries_eq460]
  decide

theorem canClimb_324_484 : canClimb 324 484 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup324, nestingLookup484]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq324 nestingEntries_eq484]
  decide

theorem canClimb_324_502 : canClimb 324 502 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup324, nestingLookup502]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq324 nestingEntries_eq502]
  decide

theorem canClimb_325_397 : canClimb 325 397 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup325, nestingLookup397]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq325 nestingEntries_eq397]
  decide

end CSL.Construction.PhysicalFramePaths

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_325_428 : canClimb 325 428 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup325, nestingLookup428]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq325 nestingEntries_eq428]
  decide

theorem canClimb_325_443 : canClimb 325 443 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup325, nestingLookup443]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq325 nestingEntries_eq443]
  decide

theorem canClimb_325_461 : canClimb 325 461 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup325, nestingLookup461]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq325 nestingEntries_eq461]
  decide

theorem canClimb_325_485 : canClimb 325 485 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup325, nestingLookup485]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq325 nestingEntries_eq485]
  decide

theorem canClimb_325_503 : canClimb 325 503 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup325, nestingLookup503]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq325 nestingEntries_eq503]
  decide

theorem canClimb_326_1 : canClimb 326 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup326, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq326 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_326_530 : canClimb 326 530 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup326, nestingLookup530]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq326 nestingEntries_eq530]
  decide

theorem canClimb_326_531 : canClimb 326 531 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup326, nestingLookup531]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq326 nestingEntries_eq531]
  decide

theorem canClimb_327_1 : canClimb 327 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup327, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq327 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_327_530 : canClimb 327 530 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup327, nestingLookup530]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq327 nestingEntries_eq530]
  decide

theorem canClimb_327_534 : canClimb 327 534 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup327, nestingLookup534]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq327 nestingEntries_eq534]
  decide

theorem canClimb_328_1 : canClimb 328 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup328, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq328 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_328_510 : canClimb 328 510 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup328, nestingLookup510]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq328 nestingEntries_eq510]
  decide

theorem canClimb_328_530 : canClimb 328 530 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup328, nestingLookup530]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq328 nestingEntries_eq530]
  decide

theorem canClimb_329_1 : canClimb 329 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup329, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq329 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_329_531 : canClimb 329 531 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup329, nestingLookup531]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq329 nestingEntries_eq531]
  decide

theorem canClimb_329_534 : canClimb 329 534 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup329, nestingLookup534]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq329 nestingEntries_eq534]
  decide

theorem canClimb_330_1 : canClimb 330 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup330, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq330 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_330_510 : canClimb 330 510 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup330, nestingLookup510]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq330 nestingEntries_eq510]
  decide

theorem canClimb_330_531 : canClimb 330 531 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup330, nestingLookup531]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq330 nestingEntries_eq531]
  decide

theorem canClimb_331_1 : canClimb 331 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup331, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq331 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_331_510 : canClimb 331 510 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup331, nestingLookup510]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq331 nestingEntries_eq510]
  decide

theorem canClimb_331_534 : canClimb 331 534 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup331, nestingLookup534]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq331 nestingEntries_eq534]
  decide

theorem canClimb_332_1 : canClimb 332 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup332, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq332 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

end CSL.Construction.PhysicalFramePaths

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_332_512 : canClimb 332 512 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup332, nestingLookup512]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq332 nestingEntries_eq512]
  decide

theorem canClimb_332_571 : canClimb 332 571 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup332, nestingLookup571]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq332 nestingEntries_eq571]
  decide

theorem canClimb_333_1 : canClimb 333 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup333, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq333 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_333_571 : canClimb 333 571 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup333, nestingLookup571]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq333 nestingEntries_eq571]
  decide

theorem canClimb_333_579 : canClimb 333 579 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup333, nestingLookup579]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq333 nestingEntries_eq579]
  decide

theorem canClimb_334_1 : canClimb 334 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup334, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq334 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_334_571 : canClimb 334 571 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup334, nestingLookup571]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq334 nestingEntries_eq571]
  decide

theorem canClimb_334_581 : canClimb 334 581 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup334, nestingLookup581]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq334 nestingEntries_eq581]
  decide

theorem canClimb_335_1 : canClimb 335 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup335, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq335 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_335_512 : canClimb 335 512 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup335, nestingLookup512]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq335 nestingEntries_eq512]
  decide

theorem canClimb_335_579 : canClimb 335 579 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup335, nestingLookup579]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq335 nestingEntries_eq579]
  decide

theorem canClimb_336_1 : canClimb 336 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup336, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq336 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_336_512 : canClimb 336 512 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup336, nestingLookup512]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq336 nestingEntries_eq512]
  decide

theorem canClimb_336_581 : canClimb 336 581 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup336, nestingLookup581]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq336 nestingEntries_eq581]
  decide

theorem canClimb_337_1 : canClimb 337 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup337, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq337 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_337_579 : canClimb 337 579 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup337, nestingLookup579]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq337 nestingEntries_eq579]
  decide

theorem canClimb_337_581 : canClimb 337 581 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup337, nestingLookup581]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq337 nestingEntries_eq581]
  decide

theorem canClimb_338_1 : canClimb 338 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup338, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq338 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_338_572 : canClimb 338 572 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup338, nestingLookup572]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq338 nestingEntries_eq572]
  decide

theorem canClimb_338_573 : canClimb 338 573 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup338, nestingLookup573]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq338 nestingEntries_eq573]
  decide

theorem canClimb_339_1 : canClimb 339 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup339, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq339 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_339_572 : canClimb 339 572 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup339, nestingLookup572]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq339 nestingEntries_eq572]
  decide

theorem canClimb_339_577 : canClimb 339 577 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup339, nestingLookup577]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq339 nestingEntries_eq577]
  decide

theorem canClimb_340_1 : canClimb 340 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup340, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq340 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

end CSL.Construction.PhysicalFramePaths

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_340_572 : canClimb 340 572 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup340, nestingLookup572]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq340 nestingEntries_eq572]
  decide

theorem canClimb_340_583 : canClimb 340 583 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup340, nestingLookup583]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq340 nestingEntries_eq583]
  decide

theorem canClimb_341_1 : canClimb 341 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup341, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq341 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_341_573 : canClimb 341 573 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup341, nestingLookup573]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq341 nestingEntries_eq573]
  decide

theorem canClimb_341_577 : canClimb 341 577 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup341, nestingLookup577]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq341 nestingEntries_eq577]
  decide

theorem canClimb_342_1 : canClimb 342 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup342, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq342 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_342_573 : canClimb 342 573 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup342, nestingLookup573]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq342 nestingEntries_eq573]
  decide

theorem canClimb_342_583 : canClimb 342 583 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup342, nestingLookup583]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq342 nestingEntries_eq583]
  decide

theorem canClimb_343_1 : canClimb 343 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup343, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq343 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_343_577 : canClimb 343 577 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup343, nestingLookup577]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq343 nestingEntries_eq577]
  decide

theorem canClimb_343_583 : canClimb 343 583 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup343, nestingLookup583]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq343 nestingEntries_eq583]
  decide

theorem canClimb_344_1 : canClimb 344 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup344, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq344 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_344_525 : canClimb 344 525 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup344, nestingLookup525]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq344 nestingEntries_eq525]
  decide

theorem canClimb_344_528 : canClimb 344 528 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup344, nestingLookup528]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq344 nestingEntries_eq528]
  decide

theorem canClimb_345_1 : canClimb 345 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup345, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq345 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_345_525 : canClimb 345 525 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup345, nestingLookup525]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq345 nestingEntries_eq525]
  decide

theorem canClimb_345_536 : canClimb 345 536 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup345, nestingLookup536]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq345 nestingEntries_eq536]
  decide

theorem canClimb_346_1 : canClimb 346 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup346, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq346 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_346_511 : canClimb 346 511 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup346, nestingLookup511]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq346 nestingEntries_eq511]
  decide

theorem canClimb_346_525 : canClimb 346 525 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup346, nestingLookup525]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq346 nestingEntries_eq525]
  decide

theorem canClimb_347_1 : canClimb 347 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup347, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq347 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_347_528 : canClimb 347 528 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup347, nestingLookup528]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq347 nestingEntries_eq528]
  decide

theorem canClimb_347_536 : canClimb 347 536 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup347, nestingLookup536]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq347 nestingEntries_eq536]
  decide

theorem canClimb_348_1 : canClimb 348 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup348, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq348 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

end CSL.Construction.PhysicalFramePaths

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_348_511 : canClimb 348 511 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup348, nestingLookup511]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq348 nestingEntries_eq511]
  decide

theorem canClimb_348_528 : canClimb 348 528 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup348, nestingLookup528]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq348 nestingEntries_eq528]
  decide

theorem canClimb_349_1 : canClimb 349 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup349, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq349 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_349_511 : canClimb 349 511 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup349, nestingLookup511]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq349 nestingEntries_eq511]
  decide

theorem canClimb_349_536 : canClimb 349 536 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup349, nestingLookup536]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq349 nestingEntries_eq536]
  decide

theorem canClimb_350_1 : canClimb 350 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup350, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq350 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_350_515 : canClimb 350 515 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup350, nestingLookup515]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq350 nestingEntries_eq515]
  decide

theorem canClimb_350_587 : canClimb 350 587 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup350, nestingLookup587]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq350 nestingEntries_eq587]
  decide

theorem canClimb_351_1 : canClimb 351 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup351, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq351 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_351_515 : canClimb 351 515 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup351, nestingLookup515]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq351 nestingEntries_eq515]
  decide

theorem canClimb_351_594 : canClimb 351 594 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup351, nestingLookup594]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq351 nestingEntries_eq594]
  decide

theorem canClimb_352_1 : canClimb 352 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup352, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq352 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_352_515 : canClimb 352 515 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup352, nestingLookup515]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq352 nestingEntries_eq515]
  decide

theorem canClimb_352_597 : canClimb 352 597 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup352, nestingLookup597]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq352 nestingEntries_eq597]
  decide

theorem canClimb_353_1 : canClimb 353 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup353, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq353 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_353_587 : canClimb 353 587 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup353, nestingLookup587]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq353 nestingEntries_eq587]
  decide

theorem canClimb_353_594 : canClimb 353 594 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup353, nestingLookup594]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq353 nestingEntries_eq594]
  decide

theorem canClimb_354_1 : canClimb 354 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup354, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq354 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_354_587 : canClimb 354 587 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup354, nestingLookup587]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq354 nestingEntries_eq587]
  decide

theorem canClimb_354_597 : canClimb 354 597 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup354, nestingLookup597]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq354 nestingEntries_eq597]
  decide

theorem canClimb_355_1 : canClimb 355 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup355, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq355 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_355_594 : canClimb 355 594 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup355, nestingLookup594]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq355 nestingEntries_eq594]
  decide

theorem canClimb_355_597 : canClimb 355 597 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup355, nestingLookup597]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq355 nestingEntries_eq597]
  decide

theorem canClimb_356_1 : canClimb 356 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup356, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq356 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

end CSL.Construction.PhysicalFramePaths

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_356_586 : canClimb 356 586 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup356, nestingLookup586]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq356 nestingEntries_eq586]
  decide

theorem canClimb_356_588 : canClimb 356 588 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup356, nestingLookup588]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq356 nestingEntries_eq588]
  decide

theorem canClimb_357_1 : canClimb 357 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup357, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq357 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_357_516 : canClimb 357 516 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup357, nestingLookup516]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq357 nestingEntries_eq516]
  decide

theorem canClimb_357_586 : canClimb 357 586 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup357, nestingLookup586]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq357 nestingEntries_eq586]
  decide

theorem canClimb_358_1 : canClimb 358 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup358, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq358 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_358_586 : canClimb 358 586 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup358, nestingLookup586]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq358 nestingEntries_eq586]
  decide

theorem canClimb_358_593 : canClimb 358 593 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup358, nestingLookup593]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq358 nestingEntries_eq593]
  decide

theorem canClimb_359_1 : canClimb 359 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup359, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq359 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_359_516 : canClimb 359 516 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup359, nestingLookup516]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq359 nestingEntries_eq516]
  decide

theorem canClimb_359_588 : canClimb 359 588 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup359, nestingLookup588]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq359 nestingEntries_eq588]
  decide

theorem canClimb_360_1 : canClimb 360 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup360, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq360 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_360_588 : canClimb 360 588 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup360, nestingLookup588]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq360 nestingEntries_eq588]
  decide

theorem canClimb_360_593 : canClimb 360 593 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup360, nestingLookup593]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq360 nestingEntries_eq593]
  decide

theorem canClimb_361_1 : canClimb 361 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup361, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq361 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_361_516 : canClimb 361 516 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup361, nestingLookup516]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq361 nestingEntries_eq516]
  decide

theorem canClimb_361_593 : canClimb 361 593 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup361, nestingLookup593]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq361 nestingEntries_eq593]
  decide

theorem canClimb_362_1 : canClimb 362 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup362, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq362 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_362_540 : canClimb 362 540 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup362, nestingLookup540]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq362 nestingEntries_eq540]
  decide

theorem canClimb_362_548 : canClimb 362 548 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup362, nestingLookup548]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq362 nestingEntries_eq548]
  decide

theorem canClimb_363_1 : canClimb 363 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup363, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq363 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_363_540 : canClimb 363 540 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup363, nestingLookup540]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq363 nestingEntries_eq540]
  decide

theorem canClimb_363_616 : canClimb 363 616 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup363, nestingLookup616]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq363 nestingEntries_eq616]
  decide

theorem canClimb_364_1 : canClimb 364 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup364, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq364 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

end CSL.Construction.PhysicalFramePaths

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_364_540 : canClimb 364 540 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup364, nestingLookup540]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq364 nestingEntries_eq540]
  decide

theorem canClimb_364_621 : canClimb 364 621 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup364, nestingLookup621]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq364 nestingEntries_eq621]
  decide

theorem canClimb_365_1 : canClimb 365 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup365, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq365 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_365_548 : canClimb 365 548 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup365, nestingLookup548]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq365 nestingEntries_eq548]
  decide

theorem canClimb_365_616 : canClimb 365 616 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup365, nestingLookup616]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq365 nestingEntries_eq616]
  decide

theorem canClimb_366_1 : canClimb 366 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup366, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq366 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_366_548 : canClimb 366 548 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup366, nestingLookup548]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq366 nestingEntries_eq548]
  decide

theorem canClimb_366_621 : canClimb 366 621 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup366, nestingLookup621]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq366 nestingEntries_eq621]
  decide

theorem canClimb_367_1 : canClimb 367 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup367, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq367 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_367_616 : canClimb 367 616 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup367, nestingLookup616]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq367 nestingEntries_eq616]
  decide

theorem canClimb_367_621 : canClimb 367 621 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup367, nestingLookup621]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq367 nestingEntries_eq621]
  decide

theorem canClimb_368_1 : canClimb 368 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup368, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq368 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_368_555 : canClimb 368 555 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup368, nestingLookup555]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq368 nestingEntries_eq555]
  decide

theorem canClimb_368_566 : canClimb 368 566 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup368, nestingLookup566]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq368 nestingEntries_eq566]
  decide

theorem canClimb_369_1 : canClimb 369 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup369, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq369 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_369_555 : canClimb 369 555 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup369, nestingLookup555]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq369 nestingEntries_eq555]
  decide

theorem canClimb_369_600 : canClimb 369 600 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup369, nestingLookup600]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq369 nestingEntries_eq600]
  decide

theorem canClimb_370_1 : canClimb 370 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup370, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq370 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_370_555 : canClimb 370 555 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup370, nestingLookup555]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq370 nestingEntries_eq555]
  decide

theorem canClimb_370_607 : canClimb 370 607 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup370, nestingLookup607]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq370 nestingEntries_eq607]
  decide

theorem canClimb_371_1 : canClimb 371 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup371, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq371 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_371_566 : canClimb 371 566 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup371, nestingLookup566]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq371 nestingEntries_eq566]
  decide

theorem canClimb_371_600 : canClimb 371 600 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup371, nestingLookup600]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq371 nestingEntries_eq600]
  decide

theorem canClimb_372_1 : canClimb 372 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup372, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq372 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

end CSL.Construction.PhysicalFramePaths

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_372_566 : canClimb 372 566 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup372, nestingLookup566]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq372 nestingEntries_eq566]
  decide

theorem canClimb_372_607 : canClimb 372 607 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup372, nestingLookup607]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq372 nestingEntries_eq607]
  decide

theorem canClimb_373_1 : canClimb 373 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup373, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq373 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_373_600 : canClimb 373 600 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup373, nestingLookup600]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq373 nestingEntries_eq600]
  decide

theorem canClimb_373_607 : canClimb 373 607 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup373, nestingLookup607]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq373 nestingEntries_eq607]
  decide

theorem canClimb_374_1 : canClimb 374 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup374, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq374 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_374_574 : canClimb 374 574 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup374, nestingLookup574]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq374 nestingEntries_eq574]
  decide

theorem canClimb_374_578 : canClimb 374 578 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup374, nestingLookup578]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq374 nestingEntries_eq578]
  decide

theorem canClimb_375_1 : canClimb 375 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup375, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq375 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_375_574 : canClimb 375 574 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup375, nestingLookup574]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq375 nestingEntries_eq574]
  decide

theorem canClimb_375_584 : canClimb 375 584 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup375, nestingLookup584]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq375 nestingEntries_eq584]
  decide

theorem canClimb_376_1 : canClimb 376 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup376, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq376 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_376_574 : canClimb 376 574 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup376, nestingLookup574]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq376 nestingEntries_eq574]
  decide

theorem canClimb_376_595 : canClimb 376 595 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup376, nestingLookup595]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq376 nestingEntries_eq595]
  decide

theorem canClimb_377_1 : canClimb 377 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup377, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq377 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_377_578 : canClimb 377 578 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup377, nestingLookup578]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq377 nestingEntries_eq578]
  decide

theorem canClimb_377_584 : canClimb 377 584 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup377, nestingLookup584]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq377 nestingEntries_eq584]
  decide

theorem canClimb_378_1 : canClimb 378 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup378, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq378 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_378_578 : canClimb 378 578 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup378, nestingLookup578]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq378 nestingEntries_eq578]
  decide

theorem canClimb_378_595 : canClimb 378 595 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup378, nestingLookup595]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq378 nestingEntries_eq595]
  decide

theorem canClimb_379_1 : canClimb 379 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup379, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq379 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_379_584 : canClimb 379 584 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup379, nestingLookup584]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq379 nestingEntries_eq584]
  decide

theorem canClimb_379_595 : canClimb 379 595 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup379, nestingLookup595]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq379 nestingEntries_eq595]
  decide

theorem canClimb_380_1 : canClimb 380 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup380, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq380 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

end CSL.Construction.PhysicalFramePaths

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_380_544 : canClimb 380 544 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup380, nestingLookup544]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq380 nestingEntries_eq544]
  decide

theorem canClimb_380_552 : canClimb 380 552 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup380, nestingLookup552]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq380 nestingEntries_eq552]
  decide

theorem canClimb_381_1 : canClimb 381 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup381, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq381 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_381_544 : canClimb 381 544 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup381, nestingLookup544]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq381 nestingEntries_eq544]
  decide

theorem canClimb_381_614 : canClimb 381 614 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup381, nestingLookup614]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq381 nestingEntries_eq614]
  decide

theorem canClimb_382_1 : canClimb 382 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup382, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq382 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_382_544 : canClimb 382 544 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup382, nestingLookup544]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq382 nestingEntries_eq544]
  decide

theorem canClimb_382_622 : canClimb 382 622 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup382, nestingLookup622]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq382 nestingEntries_eq622]
  decide

theorem canClimb_383_1 : canClimb 383 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup383, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq383 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_383_552 : canClimb 383 552 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup383, nestingLookup552]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq383 nestingEntries_eq552]
  decide

theorem canClimb_383_614 : canClimb 383 614 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup383, nestingLookup614]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq383 nestingEntries_eq614]
  decide

theorem canClimb_384_1 : canClimb 384 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup384, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq384 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_384_552 : canClimb 384 552 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup384, nestingLookup552]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq384 nestingEntries_eq552]
  decide

theorem canClimb_384_622 : canClimb 384 622 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup384, nestingLookup622]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq384 nestingEntries_eq622]
  decide

theorem canClimb_385_1 : canClimb 385 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup385, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq385 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_385_614 : canClimb 385 614 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup385, nestingLookup614]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq385 nestingEntries_eq614]
  decide

theorem canClimb_385_622 : canClimb 385 622 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup385, nestingLookup622]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq385 nestingEntries_eq622]
  decide

theorem canClimb_386_1 : canClimb 386 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup386, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq386 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_386_560 : canClimb 386 560 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup386, nestingLookup560]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq386 nestingEntries_eq560]
  decide

theorem canClimb_386_568 : canClimb 386 568 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup386, nestingLookup568]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq386 nestingEntries_eq568]
  decide

theorem canClimb_387_1 : canClimb 387 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup387, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq387 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_387_560 : canClimb 387 560 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup387, nestingLookup560]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq387 nestingEntries_eq560]
  decide

theorem canClimb_387_599 : canClimb 387 599 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup387, nestingLookup599]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq387 nestingEntries_eq599]
  decide

theorem canClimb_388_1 : canClimb 388 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup388, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq388 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

end CSL.Construction.PhysicalFramePaths

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_388_517 : canClimb 388 517 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup388, nestingLookup517]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq388 nestingEntries_eq517]
  decide

theorem canClimb_388_560 : canClimb 388 560 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup388, nestingLookup560]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq388 nestingEntries_eq560]
  decide

theorem canClimb_389_1 : canClimb 389 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup389, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq389 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_389_568 : canClimb 389 568 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup389, nestingLookup568]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq389 nestingEntries_eq568]
  decide

theorem canClimb_389_599 : canClimb 389 599 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup389, nestingLookup599]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq389 nestingEntries_eq599]
  decide

theorem canClimb_390_1 : canClimb 390 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup390, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq390 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_390_517 : canClimb 390 517 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup390, nestingLookup517]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq390 nestingEntries_eq517]
  decide

theorem canClimb_390_568 : canClimb 390 568 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup390, nestingLookup568]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq390 nestingEntries_eq568]
  decide

theorem canClimb_391_1 : canClimb 391 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup391, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq391 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_391_517 : canClimb 391 517 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup391, nestingLookup517]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq391 nestingEntries_eq517]
  decide

theorem canClimb_391_599 : canClimb 391 599 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup391, nestingLookup599]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq391 nestingEntries_eq599]
  decide

theorem canClimb_392_1 : canClimb 392 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup392, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq392 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_392_513 : canClimb 392 513 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup392, nestingLookup513]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq392 nestingEntries_eq513]
  decide

theorem canClimb_392_582 : canClimb 392 582 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup392, nestingLookup582]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq392 nestingEntries_eq582]
  decide

theorem canClimb_393_1 : canClimb 393 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup393, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq393 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_393_513 : canClimb 393 513 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup393, nestingLookup513]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq393 nestingEntries_eq513]
  decide

theorem canClimb_393_590 : canClimb 393 590 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup393, nestingLookup590]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq393 nestingEntries_eq590]
  decide

theorem canClimb_394_1 : canClimb 394 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup394, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq394 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_394_513 : canClimb 394 513 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup394, nestingLookup513]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq394 nestingEntries_eq513]
  decide

theorem canClimb_394_591 : canClimb 394 591 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup394, nestingLookup591]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq394 nestingEntries_eq591]
  decide

theorem canClimb_395_1 : canClimb 395 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup395, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq395 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_395_582 : canClimb 395 582 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup395, nestingLookup582]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq395 nestingEntries_eq582]
  decide

theorem canClimb_395_590 : canClimb 395 590 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup395, nestingLookup590]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq395 nestingEntries_eq590]
  decide

theorem canClimb_396_1 : canClimb 396 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup396, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq396 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

end CSL.Construction.PhysicalFramePaths

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_396_582 : canClimb 396 582 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup396, nestingLookup582]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq396 nestingEntries_eq582]
  decide

theorem canClimb_396_591 : canClimb 396 591 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup396, nestingLookup591]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq396 nestingEntries_eq591]
  decide

theorem canClimb_397_1 : canClimb 397 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup397, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq397 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_397_590 : canClimb 397 590 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup397, nestingLookup590]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq397 nestingEntries_eq590]
  decide

theorem canClimb_397_591 : canClimb 397 591 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup397, nestingLookup591]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq397 nestingEntries_eq591]
  decide

theorem canClimb_398_1 : canClimb 398 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup398, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq398 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_398_546 : canClimb 398 546 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup398, nestingLookup546]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq398 nestingEntries_eq546]
  decide

theorem canClimb_398_551 : canClimb 398 551 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup398, nestingLookup551]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq398 nestingEntries_eq551]
  decide

theorem canClimb_399_1 : canClimb 399 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup399, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq399 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_399_546 : canClimb 399 546 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup399, nestingLookup546]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq399 nestingEntries_eq546]
  decide

theorem canClimb_399_619 : canClimb 399 619 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup399, nestingLookup619]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq399 nestingEntries_eq619]
  decide

theorem canClimb_400_1 : canClimb 400 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup400, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq400 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_400_546 : canClimb 400 546 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup400, nestingLookup546]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq400 nestingEntries_eq546]
  decide

theorem canClimb_400_627 : canClimb 400 627 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup400, nestingLookup627]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq400 nestingEntries_eq627]
  decide

theorem canClimb_401_1 : canClimb 401 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup401, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq401 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_401_551 : canClimb 401 551 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup401, nestingLookup551]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq401 nestingEntries_eq551]
  decide

theorem canClimb_401_619 : canClimb 401 619 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup401, nestingLookup619]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq401 nestingEntries_eq619]
  decide

theorem canClimb_402_1 : canClimb 402 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup402, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq402 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_402_551 : canClimb 402 551 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup402, nestingLookup551]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq402 nestingEntries_eq551]
  decide

theorem canClimb_402_627 : canClimb 402 627 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup402, nestingLookup627]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq402 nestingEntries_eq627]
  decide

theorem canClimb_403_1 : canClimb 403 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup403, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq403 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_403_619 : canClimb 403 619 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup403, nestingLookup619]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq403 nestingEntries_eq619]
  decide

theorem canClimb_403_627 : canClimb 403 627 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup403, nestingLookup627]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq403 nestingEntries_eq627]
  decide

theorem canClimb_404_1 : canClimb 404 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup404, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq404 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

end CSL.Construction.PhysicalFramePaths

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_404_561 : canClimb 404 561 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup404, nestingLookup561]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq404 nestingEntries_eq561]
  decide

theorem canClimb_404_569 : canClimb 404 569 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup404, nestingLookup569]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq404 nestingEntries_eq569]
  decide

theorem canClimb_405_1 : canClimb 405 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup405, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq405 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_405_561 : canClimb 405 561 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup405, nestingLookup561]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq405 nestingEntries_eq561]
  decide

theorem canClimb_405_605 : canClimb 405 605 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup405, nestingLookup605]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq405 nestingEntries_eq605]
  decide

theorem canClimb_406_1 : canClimb 406 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup406, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq406 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_406_561 : canClimb 406 561 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup406, nestingLookup561]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq406 nestingEntries_eq561]
  decide

theorem canClimb_406_609 : canClimb 406 609 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup406, nestingLookup609]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq406 nestingEntries_eq609]
  decide

theorem canClimb_407_1 : canClimb 407 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup407, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq407 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_407_569 : canClimb 407 569 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup407, nestingLookup569]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq407 nestingEntries_eq569]
  decide

theorem canClimb_407_605 : canClimb 407 605 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup407, nestingLookup605]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq407 nestingEntries_eq605]
  decide

theorem canClimb_408_1 : canClimb 408 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup408, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq408 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_408_569 : canClimb 408 569 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup408, nestingLookup569]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq408 nestingEntries_eq569]
  decide

theorem canClimb_408_609 : canClimb 408 609 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup408, nestingLookup609]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq408 nestingEntries_eq609]
  decide

theorem canClimb_409_1 : canClimb 409 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup409, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq409 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_409_605 : canClimb 409 605 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup409, nestingLookup605]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq409 nestingEntries_eq605]
  decide

theorem canClimb_409_609 : canClimb 409 609 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup409, nestingLookup609]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq409 nestingEntries_eq609]
  decide

theorem canClimb_410_1 : canClimb 410 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup410, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq410 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_410_576 : canClimb 410 576 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup410, nestingLookup576]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq410 nestingEntries_eq576]
  decide

theorem canClimb_410_580 : canClimb 410 580 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup410, nestingLookup580]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq410 nestingEntries_eq580]
  decide

theorem canClimb_411_1 : canClimb 411 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup411, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq411 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_411_576 : canClimb 411 576 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup411, nestingLookup576]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq411 nestingEntries_eq576]
  decide

theorem canClimb_411_589 : canClimb 411 589 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup411, nestingLookup589]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq411 nestingEntries_eq589]
  decide

theorem canClimb_412_1 : canClimb 412 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup412, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq412 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

end CSL.Construction.PhysicalFramePaths

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_412_576 : canClimb 412 576 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup412, nestingLookup576]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq412 nestingEntries_eq576]
  decide

theorem canClimb_412_596 : canClimb 412 596 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup412, nestingLookup596]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq412 nestingEntries_eq596]
  decide

theorem canClimb_413_1 : canClimb 413 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup413, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq413 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_413_580 : canClimb 413 580 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup413, nestingLookup580]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq413 nestingEntries_eq580]
  decide

theorem canClimb_413_589 : canClimb 413 589 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup413, nestingLookup589]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq413 nestingEntries_eq589]
  decide

theorem canClimb_414_1 : canClimb 414 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup414, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq414 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_414_580 : canClimb 414 580 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup414, nestingLookup580]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq414 nestingEntries_eq580]
  decide

theorem canClimb_414_596 : canClimb 414 596 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup414, nestingLookup596]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq414 nestingEntries_eq596]
  decide

theorem canClimb_415_1 : canClimb 415 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup415, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq415 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_415_589 : canClimb 415 589 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup415, nestingLookup589]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq415 nestingEntries_eq589]
  decide

theorem canClimb_415_596 : canClimb 415 596 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup415, nestingLookup596]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq415 nestingEntries_eq596]
  decide

theorem canClimb_416_1 : canClimb 416 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup416, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq416 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_416_542 : canClimb 416 542 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup416, nestingLookup542]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq416 nestingEntries_eq542]
  decide

theorem canClimb_416_547 : canClimb 416 547 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup416, nestingLookup547]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq416 nestingEntries_eq547]
  decide

theorem canClimb_417_1 : canClimb 417 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup417, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq417 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_417_542 : canClimb 417 542 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup417, nestingLookup542]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq417 nestingEntries_eq542]
  decide

theorem canClimb_417_617 : canClimb 417 617 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup417, nestingLookup617]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq417 nestingEntries_eq617]
  decide

theorem canClimb_418_1 : canClimb 418 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup418, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq418 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_418_518 : canClimb 418 518 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup418, nestingLookup518]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq418 nestingEntries_eq518]
  decide

theorem canClimb_418_542 : canClimb 418 542 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup418, nestingLookup542]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq418 nestingEntries_eq542]
  decide

theorem canClimb_419_1 : canClimb 419 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup419, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq419 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_419_547 : canClimb 419 547 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup419, nestingLookup547]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq419 nestingEntries_eq547]
  decide

theorem canClimb_419_617 : canClimb 419 617 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup419, nestingLookup617]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq419 nestingEntries_eq617]
  decide

theorem canClimb_420_1 : canClimb 420 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup420, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq420 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

end CSL.Construction.PhysicalFramePaths

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_420_518 : canClimb 420 518 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup420, nestingLookup518]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq420 nestingEntries_eq518]
  decide

theorem canClimb_420_547 : canClimb 420 547 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup420, nestingLookup547]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq420 nestingEntries_eq547]
  decide

theorem canClimb_421_1 : canClimb 421 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup421, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq421 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_421_518 : canClimb 421 518 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup421, nestingLookup518]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq421 nestingEntries_eq518]
  decide

theorem canClimb_421_617 : canClimb 421 617 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup421, nestingLookup617]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq421 nestingEntries_eq617]
  decide

theorem canClimb_422_1 : canClimb 422 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup422, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq422 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_422_558 : canClimb 422 558 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup422, nestingLookup558]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq422 nestingEntries_eq558]
  decide

theorem canClimb_422_563 : canClimb 422 563 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup422, nestingLookup563]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq422 nestingEntries_eq563]
  decide

theorem canClimb_423_1 : canClimb 423 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup423, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq423 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_423_558 : canClimb 423 558 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup423, nestingLookup558]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq423 nestingEntries_eq558]
  decide

theorem canClimb_423_602 : canClimb 423 602 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup423, nestingLookup602]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq423 nestingEntries_eq602]
  decide

theorem canClimb_424_1 : canClimb 424 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup424, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq424 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_424_558 : canClimb 424 558 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup424, nestingLookup558]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq424 nestingEntries_eq558]
  decide

theorem canClimb_424_612 : canClimb 424 612 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup424, nestingLookup612]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq424 nestingEntries_eq612]
  decide

theorem canClimb_425_1 : canClimb 425 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup425, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq425 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_425_563 : canClimb 425 563 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup425, nestingLookup563]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq425 nestingEntries_eq563]
  decide

theorem canClimb_425_602 : canClimb 425 602 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup425, nestingLookup602]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq425 nestingEntries_eq602]
  decide

theorem canClimb_426_1 : canClimb 426 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup426, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq426 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_426_563 : canClimb 426 563 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup426, nestingLookup563]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq426 nestingEntries_eq563]
  decide

theorem canClimb_426_612 : canClimb 426 612 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup426, nestingLookup612]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq426 nestingEntries_eq612]
  decide

theorem canClimb_427_1 : canClimb 427 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup427, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq427 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_427_602 : canClimb 427 602 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup427, nestingLookup602]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq427 nestingEntries_eq602]
  decide

theorem canClimb_427_612 : canClimb 427 612 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup427, nestingLookup612]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq427 nestingEntries_eq612]
  decide

theorem canClimb_428_1 : canClimb 428 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup428, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq428 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

end CSL.Construction.PhysicalFramePaths

/-! Generated physical-frame checks. Uncompiled until a build record exists. -/
namespace CSL.Construction.PhysicalFramePaths
open FiniteCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem canClimb_428_514 : canClimb 428 514 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup428, nestingLookup514]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq428 nestingEntries_eq514]
  decide

theorem canClimb_428_575 : canClimb 428 575 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup428, nestingLookup575]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq428 nestingEntries_eq575]
  decide

theorem canClimb_429_1 : canClimb 429 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup429, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq429 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_429_575 : canClimb 429 575 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup429, nestingLookup575]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq429 nestingEntries_eq575]
  decide

theorem canClimb_429_585 : canClimb 429 585 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup429, nestingLookup585]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq429 nestingEntries_eq585]
  decide

theorem canClimb_430_1 : canClimb 430 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup430, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq430 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_430_575 : canClimb 430 575 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup430, nestingLookup575]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq430 nestingEntries_eq575]
  decide

theorem canClimb_430_592 : canClimb 430 592 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup430, nestingLookup592]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq430 nestingEntries_eq592]
  decide

theorem canClimb_431_1 : canClimb 431 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup431, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq431 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_431_514 : canClimb 431 514 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup431, nestingLookup514]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq431 nestingEntries_eq514]
  decide

theorem canClimb_431_585 : canClimb 431 585 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup431, nestingLookup585]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq431 nestingEntries_eq585]
  decide

theorem canClimb_432_1 : canClimb 432 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup432, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq432 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_432_514 : canClimb 432 514 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup432, nestingLookup514]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq432 nestingEntries_eq514]
  decide

theorem canClimb_432_592 : canClimb 432 592 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup432, nestingLookup592]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq432 nestingEntries_eq592]
  decide

theorem canClimb_433_1 : canClimb 433 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup433, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq433 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_433_585 : canClimb 433 585 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup433, nestingLookup585]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq433 nestingEntries_eq585]
  decide

theorem canClimb_433_592 : canClimb 433 592 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup433, nestingLookup592]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq433 nestingEntries_eq592]
  decide

theorem canClimb_434_1 : canClimb 434 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup434, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq434 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_434_535 : canClimb 434 535 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup434, nestingLookup535]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq434 nestingEntries_eq535]
  decide

theorem canClimb_434_538 : canClimb 434 538 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup434, nestingLookup538]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq434 nestingEntries_eq538]
  decide

theorem canClimb_435_1 : canClimb 435 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup435, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq435 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

theorem canClimb_435_535 : canClimb 435 535 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup435, nestingLookup535]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq435 nestingEntries_eq535]
  decide

theorem canClimb_435_629 : canClimb 435 629 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup435, nestingLookup629]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq435 nestingEntries_eq629]
  decide

theorem canClimb_436_1 : canClimb 436 1 = true := by
  unfold canClimb
  rw [frameNested_eq, nestingLookup436, nestingLookup001]
  rw [nestedCheck_eq_function _ _ _ _ nestingEntries_eq436 nestingIdentity_entries]
  rw [nestingIdentity_denominator, functionNestedCheck_identity]
  decide

end CSL.Construction.PhysicalFramePaths


