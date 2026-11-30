-- Prove2me | Definitions.hex_a7.hex_43.Def_dusart_theta_mesh_compact_interval04
-- name    : dusart_theta_mesh_compact_interval04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T02:59:04.764734+00:00
-- url     : https://prove2.me/theorems/a74359ae-8d96-4bcd-bf8f-86c651de5e10
-- title:
--   Certified theta upper interval from 4831174912 to 6441787648
-- statement:
--   Put $a=4831174912$, $b=6441787648$, $u=4831110639262732$, and $v=6441698088936622$. The Chebyshev theta function satisfies
--
--   $$10^6\theta(a)\le u\ \Longrightarrow\ \left(10^6\theta(b)\le v\quad\text{and}\quad\forall x\in[a,b),\ \theta(x)\le x+100000+x/10000\right).$$
--
--   This certifies one contiguous interval of the upper bound used in the finite fourth-power logarithmic theta estimate. The endpoint carry can be passed to the next interval.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Complete finite interval certificate.

import Definitions.hex_e4.hex_a6.Def_dusart_theta_mesh_compact_soundness
import Theorems.hex_48.hex_60.Thm_dusart_theta_mesh_generic_group384
import Theorems.hex_5f.hex_af.Thm_dusart_theta_mesh_generic_group385
import Theorems.hex_64.hex_7c.Thm_dusart_theta_mesh_generic_group386
import Theorems.hex_b9.hex_be.Thm_dusart_theta_mesh_generic_group387
import Theorems.hex_a6.hex_9f.Thm_dusart_theta_mesh_generic_group388
import Theorems.hex_31.hex_25.Thm_dusart_theta_mesh_generic_group389
import Theorems.hex_26.hex_18.Thm_dusart_theta_mesh_generic_group390
import Theorems.hex_48.hex_88.Thm_dusart_theta_mesh_generic_group391
import Theorems.hex_27.hex_a5.Thm_dusart_theta_mesh_generic_group392
import Theorems.hex_0c.hex_96.Thm_dusart_theta_mesh_generic_group393
import Theorems.hex_ee.hex_09.Thm_dusart_theta_mesh_generic_group394
import Theorems.hex_aa.hex_c4.Thm_dusart_theta_mesh_generic_group395
import Theorems.hex_57.hex_19.Thm_dusart_theta_mesh_generic_group396
import Theorems.hex_5d.hex_8d.Thm_dusart_theta_mesh_generic_group397
import Theorems.hex_0d.hex_56.Thm_dusart_theta_mesh_generic_group398
import Theorems.hex_03.hex_51.Thm_dusart_theta_mesh_generic_group399
import Theorems.hex_f1.hex_63.Thm_dusart_theta_mesh_generic_group400
import Theorems.hex_3e.hex_b3.Thm_dusart_theta_mesh_generic_group401
import Theorems.hex_a2.hex_b9.Thm_dusart_theta_mesh_generic_group402
import Theorems.hex_f3.hex_34.Thm_dusart_theta_mesh_generic_group403
import Theorems.hex_8c.hex_e7.Thm_dusart_theta_mesh_generic_group404
import Theorems.hex_62.hex_22.Thm_dusart_theta_mesh_generic_group405
import Theorems.hex_58.hex_d7.Thm_dusart_theta_mesh_generic_group406
import Theorems.hex_f6.hex_f2.Thm_dusart_theta_mesh_generic_group407
import Theorems.hex_91.hex_91.Thm_dusart_theta_mesh_generic_group408
import Theorems.hex_e1.hex_06.Thm_dusart_theta_mesh_generic_group409
import Theorems.hex_d8.hex_57.Thm_dusart_theta_mesh_generic_group410
import Theorems.hex_57.hex_ef.Thm_dusart_theta_mesh_generic_group411
import Theorems.hex_f2.hex_34.Thm_dusart_theta_mesh_generic_group412
import Theorems.hex_b0.hex_0a.Thm_dusart_theta_mesh_generic_group413
import Theorems.hex_07.hex_13.Thm_dusart_theta_mesh_generic_group414
import Theorems.hex_70.hex_49.Thm_dusart_theta_mesh_generic_group415
import Theorems.hex_72.hex_ac.Thm_dusart_theta_mesh_generic_group416
import Theorems.hex_3b.hex_2e.Thm_dusart_theta_mesh_generic_group417
import Theorems.hex_de.hex_0e.Thm_dusart_theta_mesh_generic_group418
import Theorems.hex_af.hex_d9.Thm_dusart_theta_mesh_generic_group419
import Theorems.hex_7f.hex_0a.Thm_dusart_theta_mesh_generic_group420
import Theorems.hex_fd.hex_e1.Thm_dusart_theta_mesh_generic_group421
import Theorems.hex_e6.hex_a0.Thm_dusart_theta_mesh_generic_group422
import Theorems.hex_7a.hex_68.Thm_dusart_theta_mesh_generic_group423
import Theorems.hex_9a.hex_3d.Thm_dusart_theta_mesh_generic_group424
import Theorems.hex_12.hex_21.Thm_dusart_theta_mesh_generic_group425
import Theorems.hex_aa.hex_f5.Thm_dusart_theta_mesh_generic_group426
import Theorems.hex_97.hex_08.Thm_dusart_theta_mesh_generic_group427
import Theorems.hex_f8.hex_6f.Thm_dusart_theta_mesh_generic_group428
import Theorems.hex_a9.hex_16.Thm_dusart_theta_mesh_generic_group429
import Theorems.hex_cb.hex_58.Thm_dusart_theta_mesh_generic_group430
import Theorems.hex_5f.hex_92.Thm_dusart_theta_mesh_generic_group431
import Theorems.hex_02.hex_84.Thm_dusart_theta_mesh_generic_group432
import Theorems.hex_d3.hex_2e.Thm_dusart_theta_mesh_generic_group433
import Theorems.hex_94.hex_0b.Thm_dusart_theta_mesh_generic_group434
import Theorems.hex_c1.hex_ba.Thm_dusart_theta_mesh_generic_group435
import Theorems.hex_52.hex_d4.Thm_dusart_theta_mesh_generic_group436
import Theorems.hex_25.hex_ee.Thm_dusart_theta_mesh_generic_group437
import Theorems.hex_b2.hex_ef.Thm_dusart_theta_mesh_generic_group438
import Theorems.hex_71.hex_46.Thm_dusart_theta_mesh_generic_group439
import Theorems.hex_82.hex_3c.Thm_dusart_theta_mesh_generic_group440
import Theorems.hex_5b.hex_75.Thm_dusart_theta_mesh_generic_group441
import Theorems.hex_69.hex_6e.Thm_dusart_theta_mesh_generic_group442
import Theorems.hex_1c.hex_e3.Thm_dusart_theta_mesh_generic_group443
import Theorems.hex_85.hex_1f.Thm_dusart_theta_mesh_generic_group444
import Theorems.hex_3c.hex_2c.Thm_dusart_theta_mesh_generic_group445
import Theorems.hex_75.hex_13.Thm_dusart_theta_mesh_generic_group446
import Theorems.hex_7b.hex_42.Thm_dusart_theta_mesh_generic_group447
import Theorems.hex_3c.hex_46.Thm_dusart_theta_mesh_generic_group448
import Theorems.hex_c9.hex_cd.Thm_dusart_theta_mesh_generic_group449
import Theorems.hex_e5.hex_0d.Thm_dusart_theta_mesh_generic_group450
import Theorems.hex_d0.hex_54.Thm_dusart_theta_mesh_generic_group451
import Theorems.hex_1a.hex_82.Thm_dusart_theta_mesh_generic_group452
import Theorems.hex_7f.hex_8f.Thm_dusart_theta_mesh_generic_group453
import Theorems.hex_8b.hex_22.Thm_dusart_theta_mesh_generic_group454
import Theorems.hex_29.hex_99.Thm_dusart_theta_mesh_generic_group455
import Theorems.hex_60.hex_15.Thm_dusart_theta_mesh_generic_group456
import Theorems.hex_74.hex_34.Thm_dusart_theta_mesh_generic_group457
import Theorems.hex_94.hex_cb.Thm_dusart_theta_mesh_generic_group458
import Theorems.hex_82.hex_87.Thm_dusart_theta_mesh_generic_group459
import Theorems.hex_61.hex_09.Thm_dusart_theta_mesh_generic_group460
import Theorems.hex_8a.hex_31.Thm_dusart_theta_mesh_generic_group461
import Theorems.hex_d8.hex_27.Thm_dusart_theta_mesh_generic_group462
import Theorems.hex_a3.hex_cd.Thm_dusart_theta_mesh_generic_group463
import Theorems.hex_13.hex_7c.Thm_dusart_theta_mesh_generic_group464
import Theorems.hex_64.hex_aa.Thm_dusart_theta_mesh_generic_group465
import Theorems.hex_cb.hex_2b.Thm_dusart_theta_mesh_generic_group466
import Theorems.hex_41.hex_02.Thm_dusart_theta_mesh_generic_group467
import Theorems.hex_43.hex_76.Thm_dusart_theta_mesh_generic_group468
import Theorems.hex_ac.hex_84.Thm_dusart_theta_mesh_generic_group469
import Theorems.hex_54.hex_be.Thm_dusart_theta_mesh_generic_group470
import Theorems.hex_ec.hex_2d.Thm_dusart_theta_mesh_generic_group471
import Theorems.hex_fb.hex_4c.Thm_dusart_theta_mesh_generic_group472
import Theorems.hex_55.hex_56.Thm_dusart_theta_mesh_generic_group473
import Theorems.hex_94.hex_db.Thm_dusart_theta_mesh_generic_group474
import Theorems.hex_bc.hex_1f.Thm_dusart_theta_mesh_generic_group475
import Theorems.hex_df.hex_e0.Thm_dusart_theta_mesh_generic_group476
import Theorems.hex_6c.hex_5c.Thm_dusart_theta_mesh_generic_group477
import Theorems.hex_79.hex_5f.Thm_dusart_theta_mesh_generic_group478
import Theorems.hex_47.hex_0d.Thm_dusart_theta_mesh_generic_group479
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartCompactIntervals
theorem interval4_generic : DusartNumeric.GenericSpec 4831174912 6441787648 4831110639262732 6441698088936622 := by
 intro S step compose
 exact (compose (compose (compose (compose (compose (compose (dusart_theta_mesh_generic_group384 S step @compose) (compose (dusart_theta_mesh_generic_group385 S step @compose) (dusart_theta_mesh_generic_group386 S step @compose))) (compose (dusart_theta_mesh_generic_group387 S step @compose) (compose (dusart_theta_mesh_generic_group388 S step @compose) (dusart_theta_mesh_generic_group389 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group390 S step @compose) (compose (dusart_theta_mesh_generic_group391 S step @compose) (dusart_theta_mesh_generic_group392 S step @compose))) (compose (dusart_theta_mesh_generic_group393 S step @compose) (compose (dusart_theta_mesh_generic_group394 S step @compose) (dusart_theta_mesh_generic_group395 S step @compose))))) (compose (compose (compose (dusart_theta_mesh_generic_group396 S step @compose) (compose (dusart_theta_mesh_generic_group397 S step @compose) (dusart_theta_mesh_generic_group398 S step @compose))) (compose (dusart_theta_mesh_generic_group399 S step @compose) (compose (dusart_theta_mesh_generic_group400 S step @compose) (dusart_theta_mesh_generic_group401 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group402 S step @compose) (compose (dusart_theta_mesh_generic_group403 S step @compose) (dusart_theta_mesh_generic_group404 S step @compose))) (compose (dusart_theta_mesh_generic_group405 S step @compose) (compose (dusart_theta_mesh_generic_group406 S step @compose) (dusart_theta_mesh_generic_group407 S step @compose)))))) (compose (compose (compose (compose (dusart_theta_mesh_generic_group408 S step @compose) (compose (dusart_theta_mesh_generic_group409 S step @compose) (dusart_theta_mesh_generic_group410 S step @compose))) (compose (dusart_theta_mesh_generic_group411 S step @compose) (compose (dusart_theta_mesh_generic_group412 S step @compose) (dusart_theta_mesh_generic_group413 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group414 S step @compose) (compose (dusart_theta_mesh_generic_group415 S step @compose) (dusart_theta_mesh_generic_group416 S step @compose))) (compose (dusart_theta_mesh_generic_group417 S step @compose) (compose (dusart_theta_mesh_generic_group418 S step @compose) (dusart_theta_mesh_generic_group419 S step @compose))))) (compose (compose (compose (dusart_theta_mesh_generic_group420 S step @compose) (compose (dusart_theta_mesh_generic_group421 S step @compose) (dusart_theta_mesh_generic_group422 S step @compose))) (compose (dusart_theta_mesh_generic_group423 S step @compose) (compose (dusart_theta_mesh_generic_group424 S step @compose) (dusart_theta_mesh_generic_group425 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group426 S step @compose) (compose (dusart_theta_mesh_generic_group427 S step @compose) (dusart_theta_mesh_generic_group428 S step @compose))) (compose (dusart_theta_mesh_generic_group429 S step @compose) (compose (dusart_theta_mesh_generic_group430 S step @compose) (dusart_theta_mesh_generic_group431 S step @compose))))))) (compose (compose (compose (compose (compose (dusart_theta_mesh_generic_group432 S step @compose) (compose (dusart_theta_mesh_generic_group433 S step @compose) (dusart_theta_mesh_generic_group434 S step @compose))) (compose (dusart_theta_mesh_generic_group435 S step @compose) (compose (dusart_theta_mesh_generic_group436 S step @compose) (dusart_theta_mesh_generic_group437 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group438 S step @compose) (compose (dusart_theta_mesh_generic_group439 S step @compose) (dusart_theta_mesh_generic_group440 S step @compose))) (compose (dusart_theta_mesh_generic_group441 S step @compose) (compose (dusart_theta_mesh_generic_group442 S step @compose) (dusart_theta_mesh_generic_group443 S step @compose))))) (compose (compose (compose (dusart_theta_mesh_generic_group444 S step @compose) (compose (dusart_theta_mesh_generic_group445 S step @compose) (dusart_theta_mesh_generic_group446 S step @compose))) (compose (dusart_theta_mesh_generic_group447 S step @compose) (compose (dusart_theta_mesh_generic_group448 S step @compose) (dusart_theta_mesh_generic_group449 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group450 S step @compose) (compose (dusart_theta_mesh_generic_group451 S step @compose) (dusart_theta_mesh_generic_group452 S step @compose))) (compose (dusart_theta_mesh_generic_group453 S step @compose) (compose (dusart_theta_mesh_generic_group454 S step @compose) (dusart_theta_mesh_generic_group455 S step @compose)))))) (compose (compose (compose (compose (dusart_theta_mesh_generic_group456 S step @compose) (compose (dusart_theta_mesh_generic_group457 S step @compose) (dusart_theta_mesh_generic_group458 S step @compose))) (compose (dusart_theta_mesh_generic_group459 S step @compose) (compose (dusart_theta_mesh_generic_group460 S step @compose) (dusart_theta_mesh_generic_group461 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group462 S step @compose) (compose (dusart_theta_mesh_generic_group463 S step @compose) (dusart_theta_mesh_generic_group464 S step @compose))) (compose (dusart_theta_mesh_generic_group465 S step @compose) (compose (dusart_theta_mesh_generic_group466 S step @compose) (dusart_theta_mesh_generic_group467 S step @compose))))) (compose (compose (compose (dusart_theta_mesh_generic_group468 S step @compose) (compose (dusart_theta_mesh_generic_group469 S step @compose) (dusart_theta_mesh_generic_group470 S step @compose))) (compose (dusart_theta_mesh_generic_group471 S step @compose) (compose (dusart_theta_mesh_generic_group472 S step @compose) (dusart_theta_mesh_generic_group473 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group474 S step @compose) (compose (dusart_theta_mesh_generic_group475 S step @compose) (dusart_theta_mesh_generic_group476 S step @compose))) (compose (dusart_theta_mesh_generic_group477 S step @compose) (compose (dusart_theta_mesh_generic_group478 S step @compose) (dusart_theta_mesh_generic_group479 S step @compose))))))))
theorem interval4 : DusartMeshUpper.Literal.Spec 4831174912 6441787648 4831110639262732 6441698088936622 :=
 DusartProvedBridge.interpret interval4_generic
end DusartCompactIntervals


